## `Z3Context` — lifecycle wrapper around Z3's reference-counted
## context plus the error-handling discipline that wraps every FFI call.
##
## ## Two contexts of "context"
##
## Z3 uses *context* for a heavyweight per-session state object that owns
## sorts, ASTs, solvers, and models. We mirror that with `Z3Context` (a
## `ref Z3ContextOwn` whose `=destroy` calls `Z3_del_context`).
##
## Separately, this module maintains a per-thread *current context* — a
## `{.threadvar.}` slot set by `newContext()` and queryable via
## `currentContext()`. Idiomatic builders downstream (e.g. `mkIntVar(name)`)
## resolve against `currentContext()` when no explicit context is supplied.
## This is the same pattern Python's `z3` library popularized for ergonomic
## use; the explicit-context API stays available for users who want it
## (each builder also accepts a `ctx: Z3Context` form via UFCS:
## `ctx.mkIntVar("x")`).
##
## Multi-threaded use composes naturally because `currentContext()` is
## per-thread. `withContext(ctx): body` temporarily swaps the current
## context for the duration of `body` (and restores the prior context on
## exit) for scoped/library-internal use that needs an explicit context
## without disturbing the caller's current setting.
##
## **Threading contract:** `docs/THREADING.md` is the canonical
## statement of what's safe across threads (per-thread contexts) and
## what's UB (sharing handles between threads). Tests covering the
## contract live in `tests/tconcurrency.nim`.
##
## ## Error handling discipline
##
## Z3's default error handler aborts the process on any API error. That's
## fatal for Nim — we can't catch `Z3_abort`. So `newContext` installs a
## no-op handler that just leaves the error code in the context. The
## `checkErr` template (used internally by every idiomatic builder)
## queries the error code after each FFI call and raises a `Z3Error`
## with both the code (as a typed `Z3ErrorCode` enum) and Z3's
## human-readable message.
##
## Users should rarely interact with `Z3Error` directly; most failures
## indicate a library bug we should fix. Specific codes worth catching:
##
## - `Z3_INVALID_USAGE` — a misuse pattern Z3 detected.
## - `Z3_MEMOUT_FAIL` — out of memory during solving.

import ./ffi, ./error
import std/tables
import std/strutils
import std/locks
import std/atomics
import softlink

# Note: `z3/error` is **not** re-exported. Modules that need the
# error discipline (`Z3Error`, `checkErr`, `raiseZ3Error`) import it
# explicitly. `z3/context` imports it only because
# `requireCurrentContext` raises `Z3Error`; that's a private
# implementation detail of context, not a re-export contract.

# ============================================================================
# Z3Context — ref-typed lifecycle wrapper
# ============================================================================

type
  Z3ContextOwn = object
    raw: RawZ3Context
    cfg: RawZ3Config
    borrowed: bool
      ## When true, this `Z3Context` is a non-owning view of a context
      ## that Z3 itself manages (e.g. the fresh context passed to a
      ## propagator's `fresh_eh`). `=destroy` skips `Z3_del_context`
      ## for borrowed contexts. See `wrapContextBorrowed` in N8.4b.
    datatypeRegistry*: Table[string, RawZ3Sort]
      ## **v0.4 step 3.** Per-context lookup table keyed by marker-type
      ## name (`$T`), populated by `declareDatatype[T]` / `declareDatatypes`
      ## with the resulting `RawZ3Sort`. Read at sortdispatch time by
      ## `sortOf(_: typedesc[Z3DatatypeValue[T]], ctx)` — the only way
      ## to resolve a runtime-built datatype sort from a compile-time
      ## typedesc. The `*` export is needed so the sibling module
      ## `z3/datatypes` (which lives outside `z3/context`) can write
      ## into the table; user code should not touch it directly.
    uninterpretedRegistry*: Table[string, RawZ3Sort]
      ## Per-context lookup table keyed by sort name, populated by
      ## `declareUninterpretedSort` with the resulting `RawZ3Sort`.
      ## Mirrors `datatypeRegistry`; read at sortdispatch time by
      ## `sortOf(_: typedesc[Z3UninterpretedVal[T]], ctx)`.
      ## The `*` export is needed so `z3/uninterpretedval` can write
      ## into the table; user code should not touch it directly.
  Z3Context* = ref Z3ContextOwn
    ## Heap-allocated, ref-counted by Nim's ORC. Held alive by anyone
    ## who needs the underlying Z3 context (ASTs, solvers, models).
    ## `=destroy` fires only when the last reference drops, at which
    ## point both the Z3 context and its config are freed.

# --- error handler installed at context creation ----------------------------

proc nimNoopErrorHandler(c: RawZ3Context, e: Z3ErrorCode) {.cdecl.} =
  ## Replaces Z3's default `abort()` handler. Doing nothing here lets
  ## the error code stay in the context for `checkErr` to inspect
  ## after the offending FFI call returns. Z3 has already set the
  ## code internally before invoking this callback.
  discard

# --- =destroy hook on the underlying object type ----------------------------
#
# Nim 2's hook signatures require the underlying object type, not the
# ref alias. Raise-free by construction (see the hook discipline in
# `z3/lifecycle`): `{.raises: [], quirky.}`, no `try`, and the raw C entry
# points rather than the softlink wrappers (which raise `SoftlinkError`
# when libz3 is not loaded). This hook can run with an exception in flight
# on the C backend; a `try` here used to swallow it.

when defined(z3CtxDestroyCount):
  var z3CtxDestroyCounter*: int
    ## Test-only instrument (slice D3, ADR-FC-0012). Compiled in only
    ## under `-d:z3CtxDestroyCount`; incremented once per
    ## `Z3ContextOwn.=destroy` invocation (before the `borrowed`
    ## early-return, so it counts every firing). Gives a test a direct
    ## way to observe the destructor actually running N times — a
    ## second, more precise instrument alongside the valgrind
    ## definitely-lost proof, which only shows aggregate leaked bytes.

proc `=destroy`(c: var Z3ContextOwn) {.raises: [], quirky.} =
  when defined(z3CtxDestroyCount):
    inc z3CtxDestroyCounter
  # A user-defined `=destroy` replaces ALL field-wise destruction
  # under `--mm:orc` — including the GC-managed `Table` fields
  # below. They're Nim-side storage we own regardless of whether
  # Z3 owns the underlying context, so release them unconditionally,
  # before (and independent of) the `borrowed` early-return.
  `=destroy`(c.datatypeRegistry)
  `=destroy`(c.uninterpretedRegistry)
  if c.borrowed: return   # Z3 owns this context; don't free it.
  let delContext = Z3_del_contextPtr()
  let delConfig = Z3_del_configPtr()
  if not c.raw.isNil and delContext != nil: delContext(c.raw)
  if not c.cfg.isNil and delConfig != nil: delConfig(c.cfg)

# ============================================================================
# Current-context threadvar
# ============================================================================

var currentZ3Ctx {.threadvar.}: Z3Context

when compileOption("threads"):
  var exitHookArmed {.threadvar.}: bool

  proc clearCurrentAtExit() {.gcsafe, raises: [].}

  proc disarmExitHook() {.gcsafe, raises: [].} =
    ## Removes this module's thread-exit handler, if registered, and
    ## frees the thread's handler list once it is empty. Safe to call
    ## from inside the handler: Nim walks the list from the end, so
    ## removing the running entry skips nothing, and an empty list
    ## leaves no entry still to run.
    if exitHookArmed:
      exitHookArmed = false
      {.cast(gcsafe).}:
        for i in countdown(nimThreadDestructionHandlers.len - 1, 0):
          if rawProc(nimThreadDestructionHandlers[i]) ==
             cast[pointer](clearCurrentAtExit):
            nimThreadDestructionHandlers.delete(i)
            break
        if nimThreadDestructionHandlers.len == 0:
          nimThreadDestructionHandlers = @[]

  proc clearCurrentAtExit() {.gcsafe, raises: [].} =
    disarmExitHook()
    currentZ3Ctx = nil

proc setSlot(ctx: Z3Context) =
  ## Every write of the current-context threadvar goes through here.
  ## Nim does not destroy threadvars when a thread ends, so a context
  ## left in the slot would outlive its thread and leak, with the native
  ## Z3 context it owns. Setting a context while none is armed registers a
  ## thread-exit handler that clears the slot, releasing that reference.
  ## Clearing the slot removes the handler again (`disarmExitHook`), so
  ## no entry is left behind in Nim's handler list, which Nim never
  ## frees. Only threads Nim created run the handler; a foreign thread
  ## must clear the slot with `setCurrentContext(nil)` before it ends,
  ## which releases both the context and the list.
  when compileOption("threads"):
    if not exitHookArmed and ctx != nil:
      exitHookArmed = true
      onThreadDestruction(clearCurrentAtExit)
    elif ctx == nil:
      disarmExitHook()
  currentZ3Ctx = ctx

proc currentContext*(): Z3Context =
  ## The current context for this thread, or `nil` if none is set.
  ## Idiomatic builders called without an explicit context resolve
  ## against this. `newContext()` sets the current context on creation;
  ## `withContext` swaps it temporarily.
  currentZ3Ctx

proc setCurrentContext*(ctx: Z3Context) =
  ## Manually replace the current context. Most users shouldn't need
  ## this — `newContext` and `withContext` handle the common cases —
  ## but it's exposed for advanced uses (e.g. installing a shared
  ## context that survives `withContext` blocks).
  setSlot(ctx)

proc requireCurrentContext*(): Z3Context =
  ## `currentContext()` with a clear failure mode for builders that
  ## can't function without one. Raises `Z3Error` with a message
  ## explaining how to fix it.
  let c = currentZ3Ctx
  if c == nil:
    var e = newException(Z3InvalidUsageError,
      "no current Z3 context; call `newContext()` once before using " &
      "context-less builders, or pass an explicit context as the first " &
      "argument (e.g. `ctx.mkIntVar(\"x\")` instead of `mkIntVar(\"x\")`)")
    e.code = Z3_INVALID_USAGE
    raise e
  c

# ============================================================================
# Construction
# ============================================================================

type LibZ3UnavailableError* = object of Defect
  ## Raised by `newContext` when the system's `libz3.so` couldn't be
  ## loaded (not installed, wrong version pattern, permission issues).
  ## Inherits from `Defect` because this is an environmental
  ## misconfiguration — recovery isn't useful at the call site; the
  ## right fix is to install libz3 and rerun. The error message
  ## carries softlink's `LoadResult.kind` so the caller can distinguish
  ## "not installed" from "missing required symbol" (i.e. libz3 too
  ## old for the symbols we declared).

var loadLock: Lock
loadLock.initLock()
var z3Ready: Atomic[bool]  ## published `true` only after loadZ3() fully returns

proc ensureLoaded*() =
  ## Idempotent first-call hook that loads libz3 via softlink. Called
  ## by `newContext`; users don't normally need to invoke this
  ## directly, but it's idempotent and cheap so calling extra times
  ## is harmless.
  ##
  ## **Thread-safe** (double-checked locking, done correctly). Two subtle
  ## races have to be closed for concurrent cold-callers — e.g. worker
  ## threads that each call `newContext()` with no prior main-thread load:
  ##
  ## 1. *Load exclusion.* `loadZ3()` mutates process-global state (the lib
  ##    handle + every resolved symbol pointer); two threads running it at
  ##    once corrupt that. `loadLock` serialises it to exactly one loader.
  ## 2. *Safe publication.* softlink's own `z3Loaded()` (handle ≠ nil) flips
  ##    true at the *start* of the load, while symbol pointers are still
  ##    being resolved — so gating on it lets a second thread proceed and
  ##    call a still-nil `Z3_mk_config` (`SoftlinkError: library not
  ##    loaded`). We instead gate on our own `z3Ready` flag, stored with
  ##    release ordering *after* `loadZ3()` fully returns and loaded with
  ##    acquire ordering, so any thread that sees it `true` also sees every
  ##    pointer the load resolved.
  if z3Ready.load(moAcquire): return
  withLock loadLock:
    if z3Ready.load(moAcquire): return
    let r = loadZ3()
    case r.kind
    of lrOk, lrOkPartial:
      discard
    of lrLibNotFound:
      raise newException(LibZ3UnavailableError,
        "libz3 not found on system. Install libz3-dev (Debian/Ubuntu), " &
        "z3 (Homebrew/Arch), or copy libz3.so.4 from the Z3 GitHub releases " &
        "into the loader path.")
    of lrSymbolNotFound:
      raise newException(LibZ3UnavailableError,
        "libz3 loaded but a required symbol is missing (likely too-old Z3 " &
        "version): " & r.symbol & ". nim-z3 supports Z3 4.10+; upgrade your " &
        "libz3 install.")
    z3Ready.store(true, moRelease)

proc newContext*(params: varargs[(string, string)]): Z3Context =
  ## Allocate a fresh Z3 context. Auto-loads libz3 on first call; no
  ## need to invoke `loadZ3()` separately. Optional `params` are
  ## key/value pairs passed to `Z3_set_param_value` before the context
  ## is constructed — examples:
  ##
  ## ```nim
  ## let ctx = newContext()
  ## let ctx = newContext(("model", "true"))
  ## let ctx = newContext(("model", "true"), ("proof", "true"))
  ## ```
  ##
  ## The complete list of recognized parameters lives at
  ## https://microsoft.github.io/z3guide/programming/Parameters/ .
  ## Most users want the defaults.
  ##
  ## On construction the new context becomes this thread's current
  ## context (overwriting whatever was there). To avoid that, save
  ## and restore yourself:
  ##
  ## ```nim
  ## let prev = currentContext()
  ## let ctx = newContext(...)
  ## setCurrentContext(prev)
  ## ```
  ##
  ## Raises `Z3MemoryError` (a `Z3Error`) if Z3 cannot allocate the
  ## context, e.g. under a too-low global `memory_max_size`; the current
  ## context is left unchanged in that case.
  ensureLoaded()
  let cfg = Z3_mk_config()
  for (k, v) in params:
    Z3_set_param_value(cfg, k.cstring, v.cstring)
  let raw = Z3_mk_context_rc(cfg)
  if raw.isNil:
    # Z3 returns a nil context when it cannot allocate one (the process-wide
    # `memory_max_size` is exhausted). There is no context to query for an
    # error code or message, and the error handler cannot be installed on
    # it. Release the config, which nothing owns yet, and raise before any
    # `Z3Context` exists or the thread-local slot is written.
    let delConfig = Z3_del_configPtr()
    if delConfig != nil: delConfig(cfg)
    var e = newException(Z3MemoryError,
      "Z3 could not create a context: out of memory (is the process-wide " &
      "`memory_max_size` set too low?)")
    e.code = Z3_MEMOUT_FAIL
    raise e
  # Replace Z3's default abort-on-error handler so error codes can
  # be inspected after each call rather than terminating the process.
  Z3_set_error_handler(raw, nimNoopErrorHandler)
  result = Z3Context(raw: raw, cfg: cfg)
  setSlot(result)

template withContext*(ctx: Z3Context, body: untyped) =
  ## Temporarily install `ctx` as the current context for the duration
  ## of `body`; restore the prior current context on exit. Use this
  ## when a code region needs to operate against a specific context
  ## without disturbing the caller's setting:
  ##
  ## ```nim
  ## let scratch = newContext()
  ## withContext(scratch):
  ##   let p = mkBoolVar("p")
  ##   # ... transient work in `scratch` ...
  ## # current context is restored here, scratch is destroyed when
  ## # the last reference drops.
  ## ```
  ##
  ## The restore happens via `finally` so an exception thrown inside
  ## `body` still leaves the caller's current context intact.
  let prev = currentZ3Ctx
  setSlot(ctx)
  try:
    body
  finally:
    setSlot(prev)

# ============================================================================
# Raw-handle accessors (for the FFI-facing layer)
# ============================================================================

proc interrupt*(ctx: Z3Context) {.raises: [], gcsafe.} =
  ## Cancel any in-flight `check()` / `optimize.check()` /
  ## `fixedpoint.query()` on `ctx`. The cancelled call returns
  ## `zsUnknown` and `reasonUnknown()` reads `"interrupted"`.
  ##
  ## **Thread-safety exception.** Unlike the rest of the wrapper —
  ## which follows Z3's one-context-one-thread discipline (see
  ## docs/THREADING.md) — `interrupt` is the documented exception
  ## designed to be called from a *different* thread than the one
  ## running the long operation. Calling it from the same thread is
  ## a no-op (there's no in-flight operation to cancel).
  ##
  ## Z3 honours the cancellation between decision-procedure phases,
  ## not necessarily mid-instruction; the latency is typically
  ## sub-millisecond on the standard tactics but can be longer for
  ## bespoke tactic pipelines that don't poll the cancellation flag.
  ##
  ## No-op if `ctx` has already been finalized.
  if ctx != nil and not ctx.raw.isNil:
    {.cast(gcsafe).}:
      try:
        Z3_interrupt(ctx.raw)
      except CatchableError:
        # SoftlinkError can theoretically fire on Z3 symbol resolution;
        # treat as a no-op (`interrupt` is a best-effort signal). The
        # `gcsafe` cast is sound because Z3_interrupt does not touch
        # Nim GC state — the softlink dispatch is a function-pointer
        # call whose target was bound at module init.
        discard

proc raw*(ctx: Z3Context): RawZ3Context {.inline.} =
  ## Underlying `RawZ3Context` handle. Used by other idiomatic modules
  ## that pass the raw handle to FFI calls. Returns a nil handle if
  ## the context has already been finalized — callers should check
  ## with `not ctx.raw.isNil` before passing to FFI.
  if ctx == nil: result else: ctx.raw

proc wrapContextBorrowed*(rawCtx: RawZ3Context): Z3Context =
  ## Wrap a raw Z3 context that Z3 itself owns (e.g. the `newContext`
  ## pointer passed to a propagator's `fresh_eh` callback). The returned
  ## `Z3Context` is a non-owning view: its `=destroy` will NOT call
  ## `Z3_del_context`, preventing double-free with Z3's own cleanup.
  ##
  ## Use exclusively for short-lived wrapping inside propagator shims and
  ## similar FFI callbacks where Z3 controls the context lifetime.
  ## N8.4b.
  Z3Context(raw: rawCtx, borrowed: true)

proc enableConcurrentDecRef*(ctx: Z3Context) =
  ## Notify Z3 that `Z3_dec_ref` may be called from threads other than
  ## the one that owns `ctx`. After this call Z3 protects its internal
  ## reference-count updates with a lock, making cross-thread dec_ref
  ## safe.
  ##
  ## **Call before spawning any thread that will release (dec_ref) AST
  ## objects belonging to `ctx`.** Calling multiple times is a no-op.
  ##
  ## This is the typed surface for `Z3_enable_concurrent_dec_ref` (N9.5).
  ## The default mode (single-thread dec_ref) has zero locking overhead;
  ## enable this only when you know multiple threads will share ownership
  ## of ASTs from the same context.
  Z3_enable_concurrent_dec_ref(ctx.raw)

proc newScratchContext*(params: varargs[(string, string)]): Z3Context =
  ## Allocate a fresh Z3 context with concurrent dec_ref already enabled,
  ## ready to use as a worker-thread scratch space without a separate
  ## `enableConcurrentDecRef` call. Equivalent to:
  ##
  ## ```nim
  ## let ctx = newContext(params...)
  ## enableConcurrentDecRef(ctx)
  ## ctx
  ## ```
  ##
  ## Accepts the same optional `params` as `newContext` (key/value pairs
  ## passed to `Z3_set_param_value` before construction). Like `newContext`,
  ## the new context becomes this thread's current context on return.
  ##
  ## **Intended use:** spawn a thread, call `newScratchContext()` inside
  ## it, and work entirely within that thread. The concurrent-dec_ref flag
  ## makes it safe for ASTs to be released from sibling threads (e.g. via
  ## a shared ref-counting scheme), which is the common pattern when a
  ## scratch context's results are passed back to a coordinating thread.
  ##
  ## N10.12.
  result = newContext(params)
  enableConcurrentDecRef(result)

# Error handling (`Z3Error`, `raiseZ3Error`, `checkErr`, `checkErrVoid`)
# moved to `z3/error` in v0.5 step 1. Cross-cutting modules import
# `./error` directly; this module no longer owns the error surface.

# ============================================================================
# Version probes
# ============================================================================
#
# Loading libz3 lazily means we don't know what version we got until
# someone asks. These probes are the canonical way to ask. They're
# also the public-facing test points for the multi-version CI matrix:
# `tversion.nim` calls them across every Z3 release the matrix targets.

type Z3VersionInfo* = tuple[major, minor, build, revision: int]
  ## Component-wise libz3 version. All four fields come from
  ## `Z3_get_version`; revision is the upstream build-number field
  ## (effectively a tiebreaker for same-release nightlies).

proc z3Version*(): Z3VersionInfo =
  ## Component-wise version of the loaded libz3. Triggers `ensureLoaded`
  ## if the library hasn't been loaded yet, so calling it before any
  ## `newContext()` is fine — the typical first-call pattern.
  ##
  ## ```nim
  ## let v = z3Version()
  ## if v.major == 4 and v.minor < 11:
  ##   echo "warning: libz3 ", v, " missing some features used by lib X"
  ## ```
  ensureLoaded()
  var mj, mn, bd, rv: cuint
  Z3_get_version(addr mj, addr mn, addr bd, addr rv)
  (int(mj), int(mn), int(bd), int(rv))

proc z3FullVersion*(): string =
  ## Vendor-formatted version string, e.g. "4.13.3.0". Always equivalent
  ## to `$z3Version().major & "." & …` modulo whitespace, but the vendor
  ## string is the canonical wire form (it's what `z3 --version` prints).
  ##
  ## `Z3_get_full_version()` prepends a `"Z3 "` tag (it returns
  ## `"Z3 4.13.3.0"`); this strips it so the result is the bare dotted
  ## version the docstring promises — matching `z3Version()` and the
  ## `versionProbe` in `z3/ffi.nim`.
  ensureLoaded()
  result = ($Z3_get_full_version()).strip()
  if result.startsWith("Z3 "):
    result = result[3 .. ^1].strip()

proc finalizeZ3Memory*() =
  ## Process-wide Z3 cleanup. Frees Z3's internal globals (hash-cons
  ## tables, allocator pools) that survive per-context destruction.
  ## Call from a single shutdown hook if you want sanitisers to report
  ## clean exit; safe to call multiple times. **No further Z3 API may
  ## be invoked from this process after this returns.**
  if z3Loaded():
    Z3_finalize_memory()

# `checkErrVoid` moved to `z3/error` in v0.5 step 1.

# ============================================================================
# AST print mode (N8.10)
# ============================================================================

type AstPrintMode* = enum
  ## Controls how Z3 renders AST nodes to strings (via `Z3_ast_to_string`
  ## and related calls, surfaced through Nim's `$` operator on typed
  ## AST families).
  ##
  ## Maps directly onto Z3's `Z3_ast_print_mode` C enum:
  ##
  ## - `apSmtLib2Full` (0) — `Z3_PRINT_SMTLIB_FULL`. Verbose SMTLIB
  ##   format; each sub-expression is re-printed at every occurrence.
  ##   This is Z3's default mode.
  ## - `apLowLevel` (1) — `Z3_PRINT_LOW_LEVEL`. Internal low-level
  ##   format; wraps sorts explicitly (`(Int x)` instead of `x`).
  ##   Useful for debugging library internals.
  ## - `apSmtLibCompliant` (2) — `Z3_PRINT_SMTLIB2_COMPLIANT`.
  ##   SMTLIB 2.x compliant output; shared sub-expressions are
  ##   lifted into `let`-bindings to avoid exponential blowup.
  ##
  ## Use `setAstPrintMode` to apply a mode to a specific context.
  apSmtLib2Full      ## Z3_PRINT_SMTLIB_FULL = 0
  apLowLevel         ## Z3_PRINT_LOW_LEVEL = 1
  apSmtLibCompliant  ## Z3_PRINT_SMTLIB2_COMPLIANT = 2

proc setAstPrintMode*(ctx: Z3Context, mode: AstPrintMode) =
  ## Set the AST printing mode for `ctx`. Affects all subsequent `$ast`
  ## calls (and any other API that routes through `Z3_ast_to_string`) on
  ## this context. The mode is per-context and sticky until changed.
  ##
  ## See `AstPrintMode` for mode semantics and the mapping to Z3's
  ## `Z3_ast_print_mode` C enum.
  ##
  ## See also `z3/pretty.reformat` / `pretty[T]` — the Nim-side
  ## re-indenter that operates on top of Z3's flat string output and is
  ## unaffected by the print mode choice.
  Z3_set_ast_print_mode(ctx.raw, cuint(mode))
