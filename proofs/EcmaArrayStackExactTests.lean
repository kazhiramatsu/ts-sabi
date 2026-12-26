import EcmaArrayStackExact

namespace ECMA.Arrays.Sparse.Stack.ExactTests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

private def stackPolynomialTS := letters "export function differenceOfSquares(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push((old + c) * (old - c));
    return out;
}

function differenceOfSquares_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev * prev - c * c : y === xs[i]);
}
"
private def stackPolynomialJS := letters "export function differenceOfSquares(xs, c) {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push((old + c) * (old - c));
    return out;
}
function differenceOfSquares_ensures(xs, c, result) {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev * prev - c * c : y === xs[i]);
}
"

private def stackPolynomialFaultTS := letters "export function hiddenProduct(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old * (old - 1n) * c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n));
    return out;
}

function hiddenProduct_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev - prev : y === xs[i]);
}
"
private def stackPolynomialFaultJS := letters "export function hiddenProduct(xs, c) {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old * (old - 1n) * c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n));
    return out;
}
function hiddenProduct_ensures(xs, c, result) {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev - prev : y === xs[i]);
}
"

private def stackDefaultFaultTS := letters "export function wrongEmpty(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}

function wrongEmpty_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + c : y === xs[i]);
}
"
private def stackDefaultFaultJS := letters "export function wrongEmpty(xs, c) {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}
function wrongEmpty_ensures(xs, c, result) {
    const prev = xs.at(-1) ?? 1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + c : y === xs[i]);
}
"

private theorem polynomial : ProgramCorrect stackPolynomialTS stackPolynomialJS := by
  apply proved_all
  · rfl'
  · decide +kernel

private theorem wrong : ¬ ProgramCorrect stackPolynomialFaultTS stackPolynomialFaultJS := by
  apply refuted_all
  · rfl'
  · rfl'
  · decide +kernel

-- Both variables are required. The input-side factors vanish at 0 and
-- 1, and the capture-side factors vanish for each integer from -2 to 2.
example :
    ∃ f, readPair stackPolynomialFaultTS stackPolynomialFaultJS = some f ∧
      ShortestFailure stackPolynomialFaultTS stackPolynomialFaultJS f [2] 9 ∧
      f.newLast [2] 9 = 110880 ∧ f.specLast [2] 9 = 0 := by
  let f := (readPair stackPolynomialFaultTS stackPolynomialFaultJS).get (by rfl')
  have parsed : readPair stackPolynomialFaultTS stackPolynomialFaultJS = some f := by rfl'
  exact ⟨f,parsed,exact_failure parsed (by rfl') (by unfold f; decide +kernel),
    by unfold f; decide +kernel,by unfold f; decide +kernel⟩

-- The empty input exposes disagreement between the nullish defaults.
example :
    (readPair stackDefaultFaultTS stackDefaultFaultJS).bind File.findExact =
      some ([],0) := by
  decide +kernel

end ECMA.Arrays.Sparse.Stack.ExactTests
