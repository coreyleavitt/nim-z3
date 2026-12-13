## `newContext` under Z3 memory exhaustion (nelli RFC-0016 INF-06).
##
## With the process-wide `memory_max_size` set below what Z3 needs to build
## a context, `Z3_mk_context_rc` returns a nil context. `newContext` must
## raise a typed `Z3Error` rather than dereference it (SIGSEGV at 1,
## the same family of limits aborts or crashes before the fix), and must leave this thread's
## current-context slot untouched.

import std/[unittest, strutils]
import z3

suite "newContext — Z3 memory exhaustion":
  teardown:
    resetGlobalParams()

  for limit in ["1", "16"]:
    test "memory_max_size " & limit & " raises Z3Error, not a crash":
      let prev = newContext()
      check currentContext() == prev
      setGlobalParam("memory_max_size", limit)
      var raised = false
      var msg = ""
      try:
        discard newContext()
      except Z3Error as e:
        raised = true
        msg = e.msg
      resetGlobalParams()
      check raised
      check "memory" in msg
      # No partially-initialised context leaked into the thread slot.
      check currentContext() == prev
      # And Z3 is usable again once the limit is lifted.
      check newContext() != nil
