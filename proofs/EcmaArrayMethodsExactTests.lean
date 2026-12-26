import EcmaArrayMethodsExact

namespace ECMA.Arrays.Methods.ExactTests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

private def pipelineFixedTS := letters "export function fixedPoint(xs: readonly bigint[], c: bigint): bigint {
    return xs.reduce((a, x) => 2n * a - c, c);
}

function fixedPoint_ensures(xs: readonly bigint[], c: bigint, result: bigint): boolean {
    return result === xs.reduce((a, x) => 3n * a - 2n * c, c);
}
"
private def pipelineFixedJS := letters "export function fixedPoint(xs, c) {
    return xs.reduce((a, x) => 2n * a - c, c);
}
function fixedPoint_ensures(xs, c, result) {
    return result === xs.reduce((a, x) => 3n * a - 2n * c, c);
}
"

private def pipelineQuadraticTS := letters "export function weightRoots(xs: readonly bigint[], c: bigint): bigint {
    return xs.filter(x => x * x === c).map(x => x + 1n).reduce((a, x) => a + x * x, 0n);
}

function weightRoots_ensures(xs: readonly bigint[], c: bigint, result: bigint): boolean {
    return result === xs.reduce((a, v) => v * v !== c ? a : a + v * v + 2n * v + 1n, 0n);
}
"
private def pipelineQuadraticJS := letters "export function weightRoots(xs, c) {
    return xs.filter(x => x * x === c).map(x => x + 1n).reduce((a, x) => a + x * x, 0n);
}
function weightRoots_ensures(xs, c, result) {
    return result === xs.reduce((a, v) => v * v !== c ? a : a + v * v + 2n * v + 1n, 0n);
}
"

private def pipelinePairFaultTS := letters "export function secondStep(xs: readonly bigint[]): bigint {
    return xs.reduce((a, x) => 2n * a + x, 0n);
}

function secondStep_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => 3n * a + x, 0n);
}
"
private def pipelinePairFaultJS := letters "export function secondStep(xs) {
    return xs.reduce((a, x) => 2n * a + x, 0n);
}
function secondStep_ensures(xs, result) {
    return result === xs.reduce((a, x) => 3n * a + x, 0n);
}
"

private def pipelineQuadraticFaultTS := letters "export function forgottenRoot(xs: readonly bigint[]): bigint {
    return xs.filter(x => x * x === 15241578750190521n).reduce((a, x) => a + 1n, 0n);
}

function forgottenRoot_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => a, 0n);
}
"
private def pipelineQuadraticFaultJS := letters "export function forgottenRoot(xs) {
    return xs.filter(x => x * x === 15241578750190521n).reduce((a, x) => a + 1n, 0n);
}
function forgottenRoot_ensures(xs, result) {
    return result === xs.reduce((a, x) => a, 0n);
}
"

private theorem pipelineFixed_case : ProgramCorrect pipelineFixedTS pipelineFixedJS := by
  apply proved_all
  · rfl'
  · decide +kernel

private theorem pipelineQuadratic_case : ProgramCorrect pipelineQuadraticTS pipelineQuadraticJS := by
  apply proved_all
  · rfl'
  · decide +kernel

private theorem pipelinePairFault_case : ¬ ProgramCorrect pipelinePairFaultTS pipelinePairFaultJS := by
  apply refuted_all
  · rfl'
  · rfl'
  · decide +kernel

private theorem pipelineQuadraticFault_case : ¬ ProgramCorrect pipelineQuadraticFaultTS pipelineQuadraticFaultJS := by
  apply refuted_all
  · rfl'
  · rfl'
  · decide +kernel

-- Different multipliers do not imply distinct reachable behavior.
example :
    (readPair pipelineFixedTS pipelineFixedJS).map (fun f => (f.gains,f.findExact)) =
      some (some (2,3),none) := by
  decide +kernel

-- This discrepancy cannot be observed on the empty input or a singleton.
example : ∃ f, readPair pipelinePairFaultTS pipelinePairFaultJS = some f ∧
    ShortestFailure pipelinePairFaultTS pipelinePairFaultJS f [1,1] 0 ∧
    f.returned [1,1] 0 = 3 ∧ f.wanted [1,1] 0 = 4 := by
  let f := (readPair pipelinePairFaultTS pipelinePairFaultJS).get (by rfl')
  have parsed : readPair pipelinePairFaultTS pipelinePairFaultJS = some f := by rfl'
  exact ⟨f,parsed,exact_failure parsed (by rfl') (by unfold f; decide +kernel),
    by unfold f; decide +kernel,by unfold f; decide +kernel⟩

example :
    (readPair pipelineQuadraticFaultTS pipelineQuadraticFaultJS).bind File.findExact =
      some ([123456789],0) := by
  decide +kernel

-- A data-dependent multiplier needs a separate argument.
example :
    Gain.coefficient [1] (.mul (.var [1]) (.var [2])) = none := by
  decide +kernel

end ECMA.Arrays.Methods.ExactTests
