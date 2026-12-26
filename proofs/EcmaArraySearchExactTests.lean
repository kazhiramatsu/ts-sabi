import EcmaArraySearchExact

namespace ECMA.Arrays.Search.ExactTests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

private def arrayQuadraticTS := letters "export function triangular(xs: readonly bigint[], c: bigint): boolean {
    return xs.findLast(x => x * x + x <= 2n * c) !== undefined;
}

function triangular_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === !xs.every(y => y * (y + 1n) > c + c);
}
"
private def arrayQuadraticJS := letters "export function triangular(xs, c) {
    return xs.findLast(x => x * x + x <= 2n * c) !== undefined;
}
function triangular_ensures(xs, c, result) {
    return result === !xs.every(y => y * (y + 1n) > c + c);
}
"

private def arrayParityTS := letters "export function oddRoot(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x * x === 2n * c + 1n);
}

function oddRoot_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === (xs.findIndex(y => y * y - 1n === c * 2n) !== -1);
}
"
private def arrayParityJS := letters "export function oddRoot(xs, c) {
    return xs.some(x => x * x === 2n * c + 1n);
}
function oddRoot_ensures(xs, c, result) {
    return result === (xs.findIndex(y => y * y - 1n === c * 2n) !== -1);
}
"

private def arraySquareFaultTS := letters "export function hiddenSquare(xs: readonly bigint[]): boolean {
    return xs.some(x => x * x === 15241578750190521n);
}

function hiddenSquare_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.some(y => y * y < 0n);
}
"
private def arraySquareFaultJS := letters "export function hiddenSquare(xs) {
    return xs.some(x => x * x === 15241578750190521n);
}
function hiddenSquare_ensures(xs, result) {
    return result === xs.some(y => y * y < 0n);
}
"

private def arrayResidueFaultTS := letters "export function hiddenResidue(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x * x === 2n * c + 1n && x > 100n);
}

function hiddenResidue_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === xs.some(y => y * y < 0n);
}
"
private def arrayResidueFaultJS := letters "export function hiddenResidue(xs, c) {
    return xs.some(x => x * x === 2n * c + 1n && x > 100n);
}
function hiddenResidue_ensures(xs, c, result) {
    return result === xs.some(y => y * y < 0n);
}
"

private theorem arrayQuadratic_case : ProgramCorrect arrayQuadraticTS arrayQuadraticJS := by
  apply proved_all
  · rfl'
  · decide +kernel

private theorem arrayParity_case : ProgramCorrect arrayParityTS arrayParityJS := by
  apply proved_all
  · rfl'
  · decide +kernel

private theorem arraySquareFault_case : ¬ ProgramCorrect arraySquareFaultTS arraySquareFaultJS := by
  apply refuted_all
  · rfl'
  · rfl'
  · decide +kernel

private theorem arrayResidueFault_case : ¬ ProgramCorrect arrayResidueFaultTS arrayResidueFaultJS := by
  apply refuted_all
  · rfl'
  · rfl'
  · decide +kernel

-- The positive root is far from the literal in the source.
example :
    ∃ f, readPair arraySquareFaultTS arraySquareFaultJS = some f ∧
      ShortestFailure arraySquareFaultTS arraySquareFaultJS f [123456789] 0 ∧
      f.returned [123456789] 0 = true ∧ f.wanted [123456789] 0 = false := by
  let f := (readPair arraySquareFaultTS arraySquareFaultJS).get (by rfl')
  have parsed : readPair arraySquareFaultTS arraySquareFaultJS = some f := by rfl'
  exact ⟨f,parsed,exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel,by unfold f; decide +kernel⟩

-- The first feasible item after the cutoff lies in the odd residue class.
example :
    ∃ f, readPair arrayResidueFaultTS arrayResidueFaultJS = some f ∧
      ShortestFailure arrayResidueFaultTS arrayResidueFaultJS f [101] 5100 ∧
      f.returned [101] 5100 = true ∧ f.wanted [101] 5100 = false := by
  let f := (readPair arrayResidueFaultTS arrayResidueFaultJS).get (by rfl')
  have parsed : readPair arrayResidueFaultTS arrayResidueFaultJS = some f := by rfl'
  exact ⟨f,parsed,exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel,by unfold f; decide +kernel⟩

-- Swapping the two coordinates avoids enumerating a trillion residues.
example : Threshold.volume [⟨1000000000000,⟨0,1,0⟩⟩] = 85 := by decide +kernel

-- A product of the two variables is outside the arithmetic fragment.
example : Threshold.Rule.item.times Threshold.Rule.capture = none := by rfl

end ECMA.Arrays.Search.ExactTests
