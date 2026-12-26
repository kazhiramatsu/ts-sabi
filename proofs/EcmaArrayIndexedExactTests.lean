import EcmaArrayIndexedExact

namespace ECMA.Arrays.Indexed.ExactTests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

private def indexedPolynomialTS := letters "export function squareIndex(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((x, i) => x + BigInt(i) + c).map(v => v * v);
}

function squareIndex_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === (xs[i] + BigInt(i)) * (xs[i] + BigInt(i)) + 2n * (xs[i] + BigInt(i)) * c + c * c);
}
"
private def indexedPolynomialJS := letters "export function squareIndex(xs, c) {
    return xs.map((x, i) => x + BigInt(i) + c).map(v => v * v);
}
function squareIndex_ensures(xs, c, result) {
    return result.length === xs.length && result.every((y, i) => y === (xs[i] + BigInt(i)) * (xs[i] + BigInt(i)) + 2n * (xs[i] + BigInt(i)) * c + c * c);
}
"

private def indexedBoundariesTS := letters "export function byIndex(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((x, i) => 2n * BigInt(i) + 1n <= 9n ? x + c : x - c);
}

function byIndex_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === (5n > BigInt(i) ? xs[i] + c : xs[i] - c));
}
"
private def indexedBoundariesJS := letters "export function byIndex(xs, c) {
    return xs.map((x, i) => 2n * BigInt(i) + 1n <= 9n ? x + c : x - c);
}
function byIndex_ensures(xs, c, result) {
    return result.length === xs.length && result.every((y, i) => y === (5n > BigInt(i) ? xs[i] + c : xs[i] - c));
}
"

private def indexedPolynomialFaultTS := letters "export function missedFourth(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((x, i) => x + x * c * BigInt(i) * (BigInt(i) - 1n) * (BigInt(i) - 2n));
}

function missedFourth_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === xs[i]);
}
"
private def indexedPolynomialFaultJS := letters "export function missedFourth(xs, c) {
    return xs.map((x, i) => x + x * c * BigInt(i) * (BigInt(i) - 1n) * (BigInt(i) - 2n));
}
function missedFourth_ensures(xs, c, result) {
    return result.length === xs.length && result.every((y, i) => y === xs[i]);
}
"

private def indexedBoundaryFaultTS := letters "export function wrongLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((x, i) => 8589934588n - 2n * BigInt(i) === 0n ? x + c : x);
}

function wrongLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === xs[i]);
}
"
private def indexedBoundaryFaultJS := letters "export function wrongLast(xs, c) {
    return xs.map((x, i) => 8589934588n - 2n * BigInt(i) === 0n ? x + c : x);
}
function wrongLast_ensures(xs, c, result) {
    return result.length === xs.length && result.every((y, i) => y === xs[i]);
}
"

private def indexedBranchTS := letters "export function clip(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((v, i) => BigInt(i) < c ? -v : v);
}

function clip_ensures(values: readonly bigint[], n: bigint, ys: readonly bigint[]): boolean {
    return ys.length === values.length && ys.every((y, i) => y === (BigInt(i) >= n ? values[i] : -values[i]));
}
"
private def indexedBranchJS := letters "export function clip(xs, c) {
    return xs.map((v, i) => BigInt(i) < c ? -v : v);
}
function clip_ensures(values, n, ys) {
    return ys.length === values.length && ys.every((y, i) => y === (BigInt(i) >= n ? values[i] : -values[i]));
}
"

private theorem polynomial : ProgramCorrect indexedPolynomialTS indexedPolynomialJS := by
  apply proved_supported
  · rfl'
  · decide +kernel

private theorem branch : ProgramCorrect indexedBoundariesTS indexedBoundariesJS := by
  apply proved_supported
  · rfl'
  · decide +kernel

private theorem wrong : ¬ ProgramCorrect indexedPolynomialFaultTS indexedPolynomialFaultJS := by
  apply refuted_supported
  · rfl'
  · rfl'
  · decide +kernel

-- The index polynomial vanishes at 0, 1 and 2, for all c and x.
example :
    ∃ f, readPair indexedPolynomialFaultTS indexedPolynomialFaultJS = some f ∧
      ShortestFailure indexedPolynomialFaultTS indexedPolynomialFaultJS f 1 3 1 ∧
      f.output (witnessInput 3 1) 1 = some [1,1,1,7] := by
  let f := (readPair indexedPolynomialFaultTS indexedPolynomialFaultJS).get (by rfl')
  have parsed : readPair indexedPolynomialFaultTS indexedPolynomialFaultJS = some f := by rfl'
  exact ⟨f,parsed,search_failure parsed (by rfl') (by unfold f; decide +kernel),by rfl'⟩

-- A negative slope and an equality guard isolate the last legal index.
-- The kernel never has to construct the full input or output.
example :
    ∃ f, readPair indexedBoundaryFaultTS indexedBoundaryFaultJS = some f ∧
      ShortestFailure indexedBoundaryFaultTS indexedBoundaryFaultJS f 1 4294967294 0 ∧
      f.test 1 4294967294 0 = 1 ∧ f.expected 1 4294967294 0 = 0 := by
  let f := (readPair indexedBoundaryFaultTS indexedBoundaryFaultJS).get (by rfl')
  have parsed : readPair indexedBoundaryFaultTS indexedBoundaryFaultJS = some f := by rfl'
  exact ⟨f,parsed,search_failure parsed (by rfl') (by unfold f; decide +kernel),
    by unfold f; decide +kernel,by unfold f; decide +kernel⟩

-- A guard depending on the captured value needs a separate proof.
example :
    (readPair indexedBranchTS indexedBranchJS).map File.supported = some false := by
  decide +kernel

end ECMA.Arrays.Indexed.ExactTests
