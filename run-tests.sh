#!/usr/bin/env bash
#
# Test / example / audit runner for nim-z3.
#
# Replaces the former z3.nimble tasks. milpa is the dependency resolver
# (see ../milpa.kdl); it emits ../nim.cfg with the right --path: lines, so
# `nim c` / `nim cpp` Just Work with no manual paths. This is plain shell,
# not NimScript — nimble is not involved in the build at all, matching the
# project-wide convention (milpa / nkdl / intonaco / fresco).
#
# Usage (run from the repo root):
#   bash run-tests.sh test          [file...]  # the curated suite, both backends (default)
#   bash run-tests.sh examples      [file...]  # every example, both backends
#   bash run-tests.sh minimal                  # tminimal.nim under the canonical z3WithoutX flags
#   bash run-tests.sh counting                 # destroy-count proofs, both backends
#   bash run-tests.sh asan          [file...]  # lifecycle subset under ASan + LSan (CI gate)
#   bash run-tests.sh asan-canary              # the asan gate must catch tgate_canary's planted defect
#   bash run-tests.sh valgrind      [file...]  # lifecycle subset under valgrind (local gate)
#   bash run-tests.sh valgrind-canary          # the valgrind gate must catch the same plant
#
# An optional explicit file list overrides the curated list for `test` /
# `examples` / `asan` / `valgrind` (handy for running one file locally).

set -euo pipefail
cd "$(dirname "$0")"   # repo root, regardless of caller's cwd

# --- curated lists (ported verbatim from the former z3.nimble tasks) --------

# `test`: 145 files. tminimal.nim is intentionally excluded — it needs the
# z3WithoutX flags at compile time; run it via the `minimal` subcommand.
TESTS=(
  # Core / always-on
  tests/tffi.nim tests/tffi_opaque.nim
  tests/tcontext.nim tests/tcontext_registry.nim tests/tcontext_memout.nim
  tests/td3_ctx_release.nim tests/thandle_ctx_release.nim
  tests/thook_raise_path.nim tests/tterm_hooks_bound.nim
  tests/tgate_canary.nim
  tests/tsort.nim
  tests/tast.nim tests/tast_introspect.nim
  tests/tast_print_mode.nim
  tests/tastmap.nim
  tests/tastvector.nim
  tests/tboolean.nim
  tests/tarith.nim tests/tarith_conv.nim tests/tint_literal_64.nim
  tests/tarith_extractors.nim tests/tarith_extras.nim
  tests/tarray.nim tests/tarray_extra.nim
  tests/tarray_sort_lifetime.nim
  tests/tbitvec.nim tests/tbigbitvec.nim
  tests/tbitvec_opt.nim tests/tbitvec_overflow.nim
  tests/tbitvec_red_rot.nim tests/tbitvec_theory_conv.nim
  tests/tsolver.nim tests/tsolver_cube.nim
  tests/tsolver_misc.nim tests/tsolver_trail.nim
  tests/tmodel.nim tests/tmodel_construction.nim
  tests/tmodel_enum.nim
  tests/tpretty.nim
  tests/tproperty.nim
  tests/tversion.nim
  tests/tsimplify.nim tests/tsimplifier.nim
  tests/trewrite.nim
  tests/ttranslate.nim tests/ttranslate_generic.nim
  tests/ttranslate_parity.nim
  tests/thash.nim
  tests/tio.nim
  tests/terror.nim tests/terrortree.nim
  tests/tintrospect.nim
  tests/tdecl_introspect.nim tests/tdecl_params.nim
  # Datatypes
  tests/tdatatypes.nim tests/tdatatypes_mutual.nim
  tests/tdatatypes_nary.nim
  tests/tdatatype_enum.nim
  tests/tdatatype_introspect.nim
  tests/tdatatype_sortof.nim
  tests/tdatatype_tuple.nim
  tests/tdatatype_update_field.nim
  tests/tdatatype_var_readraw.nim
  # Quantifiers
  tests/tquantifier.nim tests/tquantifier_intro.nim
  tests/tquantifier_nary.nim tests/tquantifier_ops.nim
  # Tactics / probes / goals
  tests/ttactic.nim tests/ttactic_combinators.nim
  tests/ttactic_enum.nim
  tests/tprobe.nim
  tests/tgoal_introspect.nim
  # Optimize / fixedpoint / proof
  tests/toptimize.nim tests/toptimize_extra.nim
  tests/toptimize_extra2.nim tests/toptimize_fp.nim
  tests/tfixedpoint.nim tests/tfixedpoint_callbacks.nim
  tests/tfixedpoint_extra.nim tests/tfixedpoint_ctxbox.nim
  tests/tfixedpoint_handlers.nim tests/tfixedpoint_newlemma.nim
  tests/tfixedpoint_typed_callbacks.nim
  tests/tproof.nim
  # Float (fp)
  tests/tfp.nim
  tests/tfp_arith_lifts.nim tests/tfp_cmp_lifts.nim
  tests/tfp_eval.nim tests/tfp_from_parts.nim
  tests/tfp_numeral_decomp.nim tests/tfp_numeral_predicates.nim
  tests/tfp_renames.nim tests/tfp_sorts.nim
  tests/treal_float_lift.nim
  # Strings / sequences / regex
  tests/tstring.nim tests/tstring_codepoint.nim
  tests/tstring_introspect.nim tests/tstring_ordering.nim
  tests/tstringexport.nim
  tests/tsequence.nim
  tests/tseq_eval.nim tests/tseq_hof.nim
  tests/tseq_int_lifts.nim tests/tseq_replace.nim
  tests/tregex.nim tests/tregex_rename.nim tests/tregex_index.nim
  # Chars / arrays / sets / order / algebraic / RCF / spacer
  tests/tchar.nim tests/tchar_ordering.nim
  tests/tcharbv.nim
  tests/tsets.nim
  tests/torder.nim
  tests/talgebraic.nim tests/talgebraic_introspect.nim
  tests/talgebraic_bounds.nim
  tests/trcf.nim
  tests/tspacer.nim
  # Functions / lambdas / uninterpreted
  tests/tfuncdecl.nim tests/tfuncinterp.nim
  tests/tlambda.nim
  tests/tuninterpretedval.nim
  tests/trecfun.nim
  tests/tsubst_funs.nim
  tests/tonclause.nim
  # Concurrency / global params / interrupts
  tests/tconcurrency.nim tests/tconcurrency_logging.nim
  tests/tthread_exit_hook.nim
  tests/tglobalparams.nim
  tests/tinterrupt.nim
  tests/tpseudo_boolean.nim
  # Propagators
  tests/tpropagator.nim tests/tpropagator_advanced.nim
  tests/tpropagator_ffi.nim tests/tpropagator_exception_wall.nim
  # Misc / context
  tests/tscratch_ctx.nim
  tests/tsemantics.nim
  tests/tparamdescrs.nim
  tests/tparity.nim
  tests/tmultiversion.nim
  tests/tstats_consequences.nim
  tests/tunsat_core.nim
  # Audit / meta-tests (must stay wired in)
  tests/tdoc_audit.nim
  tests/tinline_audit.nim
  tests/tnaming_audit.nim
  tests/trunnable_audit.nim
  tests/torphan_audit.nim
  tests/tmodule_coverage_audit.nim
  tests/tdocs_sweep_audit.nim
  tests/tmigration_audit.nim
  tests/tio_roundtrip.nim
)

EXAMPLES=(
  examples/basic_solve.nim examples/nqueens.nim
  examples/bitvec_solve.nim examples/pretty_and_smt2.nim
  examples/properties.nim examples/tactic_pipeline.nim
  examples/uninterpreted_axioms.nim
  examples/float_verification.nim
  examples/string_constraints.nim
  examples/optimize_scheduling.nim
  examples/array_memory.nim
  examples/datatypes_list.nim
  examples/smt2_roundtrip.nim
)

# valgrind subset: one file per distinct lifecycle code path (the 80/20).
VALGRIND=(
  tests/tcontext.nim tests/tcontext_registry.nim tests/td3_ctx_release.nim
  tests/tast.nim tests/tbitvec.nim tests/tsolver.nim tests/tmodel.nim
  tests/tdatatypes.nim tests/tfp.nim
  tests/tfixedpoint.nim tests/tfixedpoint_ctxbox.nim tests/tfixedpoint_handlers.nim
  tests/tfixedpoint_newlemma.nim tests/tfixedpoint_typed_callbacks.nim
  tests/tprobe.nim tests/tparity.nim
)

# asan subset: the lifecycle-critical files (the former inline CI list) plus
# every family with a hand-written hook.
ASAN=(
  tests/tcontext.nim tests/tast.nim tests/tboolean.nim
  tests/tarith.nim tests/tsolver.nim tests/tmodel.nim
  tests/tbitvec.nim tests/tversion.nim
  tests/tfixedpoint_ctxbox.nim tests/tcontext_registry.nim
  tests/td3_ctx_release.nim tests/tfixedpoint_typed_callbacks.nim
  tests/tfuncdecl.nim tests/tfuncinterp.nim tests/trcf.nim
  tests/tquantifier.nim tests/tdatatypes.nim tests/tfp.nim
  tests/tdatatypes_mutual.nim tests/tdatatypes_nary.nim tests/tdatatype_sortof.nim
  tests/thandle_ctx_release.nim tests/thook_raise_path.nim
  tests/tterm_hooks_bound.nim
  tests/tthread_exit_hook.nim
)

# Both memory gates fail on any invalid read, write or free, and on any leak
# they can attribute. Suppressions name Z3-internal frames only, each with
# its reason; see the files.
ASAN_FLAGS=(
  -d:useMalloc --passC:-fsanitize=address --passL:-fsanitize=address
  # libz3 is C++ and throws internally; without libstdc++ loaded at startup
  # ASan's __cxa_throw interceptor finds no real symbol
  # ("CHECK failed: real___cxa_throw != 0").
  --passL:-lstdc++ --debugger:native
)
VALGRIND_FLAGS=(-d:debug -d:useMalloc --debugger:native --opt:none)

asan_env() {
  export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=1:halt_on_error=1}"
  export LSAN_OPTIONS="${LSAN_OPTIONS:-suppressions=$PWD/tests/lsan.supp:print_suppressions=0}"
}

run_valgrind() {
  # Fails on any valgrind error (--error-exitcode) and on any definite leak.
  local f="$1"; shift
  local bin="${f%.nim}"; local log="${bin}.valgrind.log"
  nim c --threads:on --hints:off "${VALGRIND_FLAGS[@]}" "$@" "$f"
  valgrind --leak-check=full --errors-for-leak-kinds=definite \
    --suppressions=tests/valgrind.supp --error-exitcode=1 \
    --log-file="$log" "$bin"
}

# Destroy-count proofs: each file needs its counter's define (`-d:z3CtxDestroyCount`,
# `-d:z3TermHookCount`, `-d:z3FpBoxDestroyCount`), so they run here rather than under `test`.
COUNTING_CTX=(
  tests/td3_ctx_release.nim
  tests/thandle_ctx_release.nim
  tests/thook_raise_path.nim
)
COUNTING_TERM=(
  tests/tterm_hooks_bound.nim
)
COUNTING_FPBOX=(
  tests/tfixedpoint_ctxbox.nim
)

# Canonical minimal config — all gateable theories off (cascades disable Probe).
MINIMAL_FLAGS=(
  -d:z3WithoutFP -d:z3WithoutSeq -d:z3WithoutStrings
  -d:z3WithoutRegex -d:z3WithoutFuncDecl -d:z3WithoutDatatypes
  -d:z3WithoutOptimize -d:z3WithoutTactics
)

# --- helpers ----------------------------------------------------------------

# Compile + run one file on BOTH backends. cpp is a softlink-#12 regression guard.
run_both() {
  local f="$1"; shift
  nim c   -r --threads:on --hints:off "$@" "$f"
  nim cpp -r --threads:on --hints:off "$@" "$f"
}

# --- subcommands ------------------------------------------------------------

cmd="${1:-test}"; shift || true

case "$cmd" in
  test)
    files=("$@"); [ ${#files[@]} -eq 0 ] && files=("${TESTS[@]}")
    for f in "${files[@]}"; do run_both "$f"; done
    echo "test: ${#files[@]} file(s) passed on both backends"
    ;;
  examples)
    files=("$@"); [ ${#files[@]} -eq 0 ] && files=("${EXAMPLES[@]}")
    for f in "${files[@]}"; do run_both "$f"; done
    echo "examples: ${#files[@]} example(s) passed on both backends"
    ;;
  minimal)
    run_both tests/tminimal.nim "${MINIMAL_FLAGS[@]}"
    echo "minimal-build verification: scope-hiding invariants confirmed under the canonical full-flag config"
    ;;
  counting)
    for f in "${COUNTING_CTX[@]}"; do run_both "$f" -d:useMalloc -d:z3CtxDestroyCount; done
    for f in "${COUNTING_TERM[@]}"; do run_both "$f" -d:useMalloc -d:z3TermHookCount; done
    for f in "${COUNTING_FPBOX[@]}"; do run_both "$f" -d:useMalloc -d:z3FpBoxDestroyCount; done
    echo "counting: $(( ${#COUNTING_CTX[@]} + ${#COUNTING_TERM[@]} + ${#COUNTING_FPBOX[@]} )) destroy-count proof(s) passed on both backends"
    ;;
  asan)
    files=("$@"); [ ${#files[@]} -eq 0 ] && files=("${ASAN[@]}")
    asan_env
    for f in "${files[@]}"; do
      echo "=== ASan: $f ==="
      nim c -r --threads:on --hints:off "${ASAN_FLAGS[@]}" "$f"
    done
    echo "asan: ${#files[@]} file(s) clean under ASan + LSan"
    ;;
  asan-canary)
    asan_env
    log=tests/tgate_canary.asan.log
    if nim c -r --threads:on --hints:off "${ASAN_FLAGS[@]}" -d:z3GateCanary \
        tests/tgate_canary.nim >"$log" 2>&1; then
      echo "asan-canary: the planted defect ran clean; the gate cannot fail" >&2
      exit 1
    fi
    grep -F 'ERROR: AddressSanitizer: heap-use-after-free' "$log" || {
      echo "asan-canary: the run failed without an ASan report:" >&2
      tail -20 "$log" >&2; exit 1; }
    echo "asan-canary: the gate caught the planted bad release"
    ;;
  valgrind)
    files=("$@"); [ ${#files[@]} -eq 0 ] && files=("${VALGRIND[@]}")
    for f in "${files[@]}"; do
      run_valgrind "$f"
      echo "  OK — no valgrind error and no definite leak in $f"
    done
    echo "valgrind audit: ${#files[@]} file(s) clean"
    ;;
  valgrind-canary)
    if run_valgrind tests/tgate_canary.nim -d:z3GateCanary; then
      echo "valgrind-canary: the planted defect ran clean; the gate cannot fail" >&2
      exit 1
    fi
    grep -F 'Invalid read' tests/tgate_canary.valgrind.log || {
      echo "valgrind-canary: the run failed without an invalid-read report" >&2
      exit 1; }
    echo "valgrind-canary: the gate caught the planted bad release"
    ;;
  *)
    echo "usage: bash run-tests.sh {test|examples|minimal|counting|asan|asan-canary|valgrind|valgrind-canary} [file...]" >&2
    exit 2
    ;;
esac
