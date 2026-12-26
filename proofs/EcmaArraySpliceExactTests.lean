import EcmaArraySpliceExact

namespace ECMA.Arrays.Sparse.Splice.ExactTests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

private def splicePolynomialTS := letters "export function insertSquare(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.splice(1, 2, (c + 1n) * (c - 1n));
    return out;
}

function insertSquare_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), c * c - 1n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def splicePolynomialJS := letters "export function insertSquare(xs, c) {
    const out = [...xs];
    out.splice(1, 2, (c + 1n) * (c - 1n));
    return out;
}
function insertSquare_ensures(xs, c, result) {
    const expected = [...xs.slice(0, 1), c * c - 1n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def splicePolynomialFaultTS := letters "export function badPolynomial(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSpliced(1, 2, c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n));
}

function badPolynomial_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), 0n, ...xs.slice(2)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def splicePolynomialFaultJS := letters "export function badPolynomial(xs, c) {
    return xs.toSpliced(1, 2, c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n));
}
function badPolynomial_ensures(xs, c, result) {
    const expected = [...xs.slice(0, 1), 0n, ...xs.slice(2)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def spliceInsertFaultTS := letters "export function oneMissing(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.splice(1, 2, c + 1n);
    return out;
}

function oneMissing_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), 1n + c, 7n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def spliceInsertFaultJS := letters "export function oneMissing(xs, c) {
    const out = [...xs];
    out.splice(1, 2, c + 1n);
    return out;
}
function oneMissing_ensures(xs, c, result) {
    const expected = [...xs.slice(0, 1), 1n + c, 7n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def spliceBoundaryFaultTS := letters "export function trimLast(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSpliced(4294967294, 1);
}

function trimLast_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 0), ...xs.slice(0)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def spliceBoundaryFaultJS := letters "export function trimLast(xs) {
    return xs.toSpliced(4294967294, 1);
}
function trimLast_ensures(xs, result) {
    const expected = [...xs.slice(0, 0), ...xs.slice(0)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private theorem polynomial : ProgramCorrect splicePolynomialTS splicePolynomialJS := by
  apply proved_all
  · rfl'
  · decide +kernel

private theorem value_fault :
    ¬ ProgramCorrect splicePolynomialFaultTS splicePolynomialFaultJS := by
  apply refuted_all
  · rfl'
  · rfl'
  · decide +kernel

-- Length alone would suggest an input of three elements. The first
-- value fault already occurs on [] and is invisible for c = -2,…,2.
example :
    ∃ f, readPair splicePolynomialFaultTS splicePolynomialFaultJS = some f ∧
      firstLength f.edit f.spec = some 3 ∧
      ItemsFailure splicePolynomialFaultTS splicePolynomialFaultJS f 5 ∧
      f.edit.values 5 = [2520] ∧ f.spec.values 5 = [0] := by
  let f := (readPair splicePolynomialFaultTS splicePolynomialFaultJS).get (by rfl')
  have parsed : readPair splicePolynomialFaultTS splicePolynomialFaultJS = some f := by rfl'
  exact ⟨f,parsed,by rfl',exact_items parsed (by rfl') (by unfold f; decide +kernel),
    by rfl', by rfl'⟩

example :
    (readPair splicePolynomialFaultTS splicePolynomialFaultJS).map
      (fun f => [-2,-1,0,1,2].all (fun c =>
        decide (f.edit.values c = f.spec.values c))) = some true := by
  decide +kernel

-- Different insertion counts imply different results even on [].
example :
    (readPair spliceInsertFaultTS spliceInsertFaultJS).bind File.findExact =
      some (.length 0) := by
  decide +kernel

-- No shorter input can expose a value mismatch before the length fault.
example :
    ∃ f, readPair spliceBoundaryFaultTS spliceBoundaryFaultJS = some f ∧
      LengthFailure spliceBoundaryFaultTS spliceBoundaryFaultJS f 4294967295 4294967294 4294967295 ∧
      ∀ xs : List Int, xs.length < 4294967295 → ∀ c,
        check spliceBoundaryFaultTS spliceBoundaryFaultJS xs c = some true := by
  let f := (readPair spliceBoundaryFaultTS spliceBoundaryFaultJS).get (by rfl')
  have parsed : readPair spliceBoundaryFaultTS spliceBoundaryFaultJS = some f := by rfl'
  have result := exact_length (n := 4294967295) parsed (by rfl') (by unfold f; decide +kernel)
  have actual : f.edit.lengthAt 4294967295 = 4294967294 := by unfold f; decide +kernel
  have expected : f.spec.lengthAt 4294967295 = 4294967295 := by unfold f; decide +kernel
  rw [actual,expected] at result
  exact ⟨f,parsed,result⟩

end ECMA.Arrays.Sparse.Splice.ExactTests
