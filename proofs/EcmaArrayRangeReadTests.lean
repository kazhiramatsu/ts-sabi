import EcmaArrayRangeWitness

namespace ECMA.Arrays.Sparse.RangeOps.Tests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveRanges" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Sparse.RangeOps.verify
    · rfl'
    · intro c n i legal inside
      simp [Source.letters, Numeral.digit, Option.guard, ECMA.Arrays.Sparse.RangeOps.File.pick,
        ECMA.Arrays.Sparse.RangeOps.File.expect, ECMA.Arrays.Sparse.RangeOps.Body.steps,
        ECMA.Arrays.Sparse.RangeOps.pickAt, ECMA.Arrays.Sparse.RangeOps.Step.pick,
        ECMA.Arrays.Sparse.RangeOps.Pick.compose, ECMA.Arrays.Sparse.RangeOps.origin,
        ECMA.Arrays.Sparse.RangeOps.range, ECMA.Arrays.Sparse.RangeOps.Index.position,
        ECMA.Arrays.Sparse.RangeOps.stopAt, ECMA.Arrays.Indexed.Formula.value] <;> grind))

private def rangeDoubleTS := letters "export function twice(xs: readonly bigint[]): readonly bigint[] {
    return xs.toReversed().reverse();
}

function twice_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangeDoubleJS := letters "export function twice(xs) {
    return xs.toReversed().reverse();
}
function twice_ensures(xs, result) {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def rangeEndsTS := letters "export function lastPair(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toReversed().fill(c, 0, 2).reverse();
}

function lastPair_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(c, -2);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangeEndsJS := letters "export function lastPair(xs, c) {
    return xs.toReversed().fill(c, 0, 2).reverse();
}
function lastPair_ensures(xs, c, result) {
    const expected = [...xs].fill(c, -2);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def rangeShiftTS := letters "export function movePair(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].copyWithin(1, 0, 2);
}

function movePair_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs].copyWithin(2, 1, 2).copyWithin(1, 0, 1);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangeShiftJS := letters "export function movePair(xs) {
    return [...xs].copyWithin(1, 0, 2);
}
function movePair_ensures(xs, result) {
    const expected = [...xs].copyWithin(2, 1, 2).copyWithin(1, 0, 1);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def rangePaintTS := letters "export function paintFour(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c + 1n, 0, 2).copyWithin(2, 0, 2);
}

function paintFour_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(1n + c, 0, 4);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangePaintJS := letters "export function paintFour(xs, c) {
    return [...xs].fill(c + 1n, 0, 2).copyWithin(2, 0, 2);
}
function paintFour_ensures(xs, c, result) {
    const expected = [...xs].fill(1n + c, 0, 4);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def rangeOrderFaultTS := letters "export function wrongOrder(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c, 0, 1).copyWithin(1, 0, 1);
}

function wrongOrder_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].copyWithin(1, 0, 1).fill(c, 0, 1);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangeOrderFaultJS := letters "export function wrongOrder(xs, c) {
    return [...xs].fill(c, 0, 1).copyWithin(1, 0, 1);
}
function wrongOrder_ensures(xs, c, result) {
    const expected = [...xs].copyWithin(1, 0, 1).fill(c, 0, 1);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def rangeReverseFaultTS := letters "export function wrongReverse(xs: readonly bigint[]): readonly bigint[] {
    return xs.toReversed();
}

function wrongReverse_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangeReverseFaultJS := letters "export function wrongReverse(xs) {
    return xs.toReversed();
}
function wrongReverse_ensures(xs, result) {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def rangeBoundaryFaultTS := letters "export function wrongBoundary(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c, 4294967294);
}

function wrongBoundary_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangeBoundaryFaultJS := letters "export function wrongBoundary(xs, c) {
    return [...xs].fill(c, 4294967294);
}
function wrongBoundary_ensures(xs, c, result) {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

set_option linter.unusedSimpArgs false in
private theorem rangeDouble_ok : ProgramCorrect rangeDoubleTS rangeDoubleJS := by
  proveRanges

set_option linter.unusedSimpArgs false in
private theorem rangeEnds_ok : ProgramCorrect rangeEndsTS rangeEndsJS := by
  proveRanges

set_option linter.unusedSimpArgs false in
private theorem rangeShift_ok : ProgramCorrect rangeShiftTS rangeShiftJS := by
  proveRanges

set_option linter.unusedSimpArgs false in
private theorem rangePaint_ok : ProgramCorrect rangePaintTS rangePaintJS := by
  proveRanges

private theorem wrong_order : ¬ ProgramCorrect rangeOrderFaultTS rangeOrderFaultJS := by
  apply failed_symbolic 0 2 1
  · rfl'
  · decide
  · decide
  · decide +kernel

private theorem wrong_reverse : ¬ ProgramCorrect rangeReverseFaultTS rangeReverseFaultJS := by
  apply failed_at [0,1] 0
  rfl'

-- This counterexample has the largest possible length. No large list
-- is evaluated, enumerated or passed between processes.
private theorem wrong_boundary : ¬ ProgramCorrect rangeBoundaryFaultTS rangeBoundaryFaultJS := by
  apply failed_symbolic 0 4294967295 4294967294
  · rfl'
  · decide
  · decide
  · decide +kernel

example : (readPair rangeOrderFaultTS rangeOrderFaultJS).bind (fun f => f.output [1,0] 0)
    = some [0,0] := by rfl'
example : check rangeOrderFaultTS rangeOrderFaultJS [1,0] 0 = some false := by rfl'
example : (readPair rangeEndsTS rangeEndsJS).bind (fun f => f.output [1,2,3,4] 8)
    = some [1,2,8,8] := by rfl'
open Primitive

example : (readPair rangeBoundaryFaultTS rangeBoundaryFaultJS).map (fun f =>
    let n := 4294967295
    let i := 4294967294
    ((f.marker 0 n i).index, (f.marker 0 n i).value, f.actual 0 n i, f.wanted 0 n i)) =
      some (4294967294,1,0,1) := by rfl'

private def writable := copy [1,2,3]
private def readOnlyLast := writable.put (.nat 2) { value := .big 3, writable := false }
private def stopped := chain readOnlyLast [.reverse,.fill (.big 0) (.ord 0) none]
example : stopped.error = some .typeError ∧ stopped.aliases = true ∧
    stopped.original.get (.nat 0) = .big 3 ∧ stopped.original.get (.nat 2) = .big 3 :=
  ⟨rfl,rfl,rfl,rfl⟩

-- Even the identity copy writes existing properties.
example : (chain readOnlyLast [.copyWithin (.ord 0) (.ord 0) none]).error =
    some .typeError := by rfl'

private def gap := (writable.erase (.nat 2)).state
private def closed := { gap with extensible := false }
private def lost := chain closed [.reverse,.toReversed]
example : lost.error = some .typeError ∧ lost.active.has (.nat 0) = false ∧
    lost.original.has (.nat 2) = false ∧ lost.aliases = true := ⟨rfl,rfl,rfl,rfl⟩

private def detached := chain gap [
  .fill (.big 7) (.ord 0) (some (.fromBig 1)), .toReversed,
  .fill (.big 8) (.fromBig 1) none]
example : detached.error = none ∧ detached.aliases = false ∧
    detached.original.get (.nat 0) = .big 7 ∧ detached.original.has (.nat 2) = false ∧
    detached.active.has (.nat 0) = true ∧ detached.active.get (.nat 0) = .undef ∧
    detached.active.get (.nat 2) = .big 8 := by
  exact ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

private def script (body expected : String) := letters
  ("export function f(xs,c) { return " ++ body ++
   "; } function f_ensures(xs,c,r) { const e = " ++ expected ++
   "; return r.length===e.length && r.every((x,i)=>x===e[i]); }")

example : (readJS (script "xs.toReversed().copyWithin(0,-3).fill(c,-1)"
    "[...xs].reverse().copyWithin(0,-3).fill(c,-1)")).isSome := by decide +kernel

example : ["xs", "xs.reverse()", "xs.copyWithin(1,2)", "xs.fill(0n).toReversed()",
    "[...xs,1n].reverse()", "[. ..xs].reverse()", "[...xs].reverse(1)",
    "[...xs].copyWithin(0)", "[...xs].copyWithin(1.5,2)", "[...xs].copyWithin(c,1)",
    "[...xs].copyWithin(01,1)", "[...xs].copyWithin(4294967296,1)",
    "[...xs].fill(c++)", "[...xs].fill(1)", "[...xs].fill(c+outside)", "[...xs].fill(xs[0])",
    "[...xs].fill(c,-1,2,3)", "[...xs].copyWithin(0,1).sort()", "[...xs].splice(0,1)"].all
    (fun e => (readJS (script e "[...xs]")).isNone &&
      (readJS (script "[...xs]" e)).isNone) := by decide +kernel

example : readPair rangeEndsTS (letters "export function lastPair(xs,c) {
    return xs.toReversed().fill(c,0,1).reverse();
}
function lastPair_ensures(xs,c,result) {
    const expected = [...xs].fill(c,-2);
    return result.length===expected.length && result.every((y,i)=>y===expected[i]);
}") = none := by decide +kernel

end ECMA.Arrays.Sparse.RangeOps.Tests
