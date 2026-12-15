## `mkInt` / `mkReal` must be exact for every Nim `int`, not just int32.
## `cint(n)` raised RangeDefect (checks on) or truncated (checks off).

import std/unittest
import z3

suite "integer literals — full int64 range":
  test "mkInt round-trips high(int64)":
    let ctx = newContext()
    check $mkInt(high(int64).int) == "9223372036854775807"

  test "mkInt round-trips low(int64)":
    let ctx = newContext()
    check $mkInt(low(int64).int) == "(- 9223372036854775808)"

  test "mkInt round-trips the first value past int32":
    let ctx = newContext()
    check $mkInt((int64(high(int32)) + 1).int) == "2147483648"

  test "mkInt is equal to mkBigInt of the same decimal form":
    let ctx = newContext()
    let s = newSolver()
    s.add mkInt(low(int64).int) != mkBigInt("-9223372036854775808")
    check s.check() == zsUnsat

  test "mkReal accepts a numerator and denominator past int32":
    let ctx = newContext()
    let s = newSolver()
    s.add mkReal(4294967296'i64.int, 8589934592'i64.int) == mkReal(1, 2)
    check s.check() == zsSat
    let t = newSolver()
    t.add mkReal(4294967296'i64.int, 8589934592'i64.int) != mkReal(1, 2)
    check t.check() == zsUnsat
