import EcmaArrayRangeExact

namespace ECMA.Arrays.Sparse.RangeOps.DecisionTests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

private def rangePolynomialTS := letters "export function expandLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toReversed().fill((c + 1n) * (c + 1n), 0, 1000000000).reverse();
}

function expandLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(c * c + 2n * c + 1n, -1000000000);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangePolynomialJS := letters "export function expandLast(xs, c) {
    return xs.toReversed().fill((c + 1n) * (c + 1n), 0, 1000000000).reverse();
}
function expandLast_ensures(xs, c, result) {
    const expected = [...xs].fill(c * c + 2n * c + 1n, -1000000000);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def rangePolynomialFaultTS := letters "export function missedRoot(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n), 123456789);
}

function missedRoot_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(0n, 123456789);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def rangePolynomialFaultJS := letters "export function missedRoot(xs, c) {
    return [...xs].fill(c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n), 123456789);
}
function missedRoot_ensures(xs, c, result) {
    const expected = [...xs].fill(0n, 123456789);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private theorem expansion : ProgramCorrect rangePolynomialTS rangePolynomialJS := by
  apply proved_all
  · rfl'
  · decide +kernel

private theorem wrong : ¬ ProgramCorrect rangePolynomialFaultTS rangePolynomialFaultJS := by
  apply refuted_all
  · rfl'
  · rfl'
  · decide +kernel

private theorem shortest :
    ∃ f, readPair rangePolynomialFaultTS rangePolynomialFaultJS = some f ∧
      IndexFailure rangePolynomialFaultTS rangePolynomialFaultJS f 5 123456790 123456789 ∧
      ∀ n, n < 123456790 → f.sameAt n := by
  let f := (readPair rangePolynomialFaultTS rangePolynomialFaultJS).get (by rfl')
  have parsed : readPair rangePolynomialFaultTS rangePolynomialFaultJS = some f := by rfl'
  exact ⟨f,parsed,exact_failure parsed (by rfl') (by unfold f; decide +kernel)⟩

-- The first five consecutive integer probes all miss this fault.
example :
    (readPair rangePolynomialFaultTS rangePolynomialFaultJS).map
      (fun f => [-2,-1,0,1,2].all (fun c =>
        decide (f.pick c 123456790 123456789 = f.expect c 123456790 123456789))) =
          some true := by
  decide +kernel

example :
    (readPair rangePolynomialFaultTS rangePolynomialFaultJS).map
      (fun f => (f.actual 5 123456790 123456789, f.wanted 5 123456790 123456789)) =
        some (2520,0) := by
  decide +kernel

example :
    (readPair rangePolynomialTS rangePolynomialJS).map File.findExact = some none := by
  decide +kernel

end ECMA.Arrays.Sparse.RangeOps.DecisionTests
