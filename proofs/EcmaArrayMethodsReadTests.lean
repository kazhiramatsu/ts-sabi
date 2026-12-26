import EcmaArrayMethodsRead

namespace ECMA.Arrays.Methods.Tests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveMethods" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Methods.verify
    · rfl'
    · intro c
      rfl'
    · intro c a x
      simp [Source.letters, Numeral.digit, ECMA.Arrays.Methods.File.step,
        ECMA.Arrays.Methods.File.expectedStep, ECMA.Arrays.Methods.Fold.step,
        ECMA.Arrays.Methods.emit, ECMA.Arrays.Methods.Stage.emit, ECMA.Arrays.Methods.close,
        ECMA.Arrays.Methods.Expression.eval, ECMA.AsyncFunctions.Arithmetic.eval,
        ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval,
        ECMA.Effect.put, Option.guard] <;> grind))
private def pipelineTS := letters "export function weighted(xs: readonly bigint[], factor: bigint): bigint {
    return xs.filter(x => x > 0n).map(x => x * factor).reduce((a, x) => a + x, 0n);
}

function weighted_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((sum, v) => v > 0n ? sum + v * factor : sum, 0n);
}
"
private def pipelineJS := letters "export function weighted(xs, factor) {
    return xs.filter(x => x > 0n).map(x => x * factor).reduce((a, x) => a + x, 0n);
}
function weighted_ensures(xs, factor, result) {
    return result === xs.reduce((sum, v) => v > 0n ? sum + v * factor : sum, 0n);
}
"

private def pipelineChainTS := letters "export function adjusted(values: readonly bigint[]): bigint {
    return values.map(v => v * v).filter(x => x !== 0n)
        .map(square => square + 1n).reduce((total, x) => total + x, 0n);
}

function adjusted_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, v) => v * v === 0n ? a : a + v * v + 1n, 0n);
}
"
private def pipelineChainJS := letters "export function adjusted(values) {
    return values.map(v => v * v).filter(x => x !== 0n)
        .map(square => square + 1n).reduce((total, x) => total + x, 0n);
}
function adjusted_ensures(xs, result) {
    return result === xs.reduce((a, v) => v * v === 0n ? a : a + v * v + 1n, 0n);
}
"

private def pipelineSeedTS := letters "export function clipped(values: readonly bigint[], limit: bigint): bigint {
    return values.filter(x => x < limit).map(x => limit - x)
        .reduce((total, gap) => total + gap, limit);
}

function clipped_ensures(xs: readonly bigint[], cap: bigint, result: bigint): boolean {
    return result === xs.reduce((a, v) => v < cap ? a + cap - v : a, cap);
}
"
private def pipelineSeedJS := letters "export function clipped(values, limit) {
    return values.filter(x => x < limit).map(x => limit - x)
        .reduce((total, gap) => total + gap, limit);
}
function clipped_ensures(xs, cap, result) {
    return result === xs.reduce((a, v) => v < cap ? a + cap - v : a, cap);
}
"

private def pipelineFaultTS := letters "export function wrong(xs: readonly bigint[], factor: bigint): bigint {
    return xs.filter(x => x >= 0n).map(x => x + factor).reduce((a, x) => a + x, 0n);
}

function wrong_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((a, x) => x > 0n ? a + x + factor : a, 0n);
}
"
private def pipelineFaultJS := letters "export function wrong(xs, factor) {
    return xs.filter(x => x >= 0n).map(x => x + factor).reduce((a, x) => a + x, 0n);
}
function wrong_ensures(xs, factor, result) {
    return result === xs.reduce((a, x) => x > 0n ? a + x + factor : a, 0n);
}
"

private def pipelineSeedFaultTS := letters "export function offByOne(xs: readonly bigint[]): bigint {
    return xs.map(x => x * x).reduce((a, x) => a + x, 1n);
}

function offByOne_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => a + x * x, 0n);
}
"
private def pipelineSeedFaultJS := letters "export function offByOne(xs) {
    return xs.map(x => x * x).reduce((a, x) => a + x, 1n);
}
function offByOne_ensures(xs, result) {
    return result === xs.reduce((a, x) => a + x * x, 0n);
}
"

set_option linter.unusedSimpArgs false in
private theorem weighted_ok : ProgramCorrect pipelineTS pipelineJS := by
  proveMethods

set_option linter.unusedSimpArgs false in
private theorem chain_ok : ProgramCorrect pipelineChainTS pipelineChainJS := by
  proveMethods

set_option linter.unusedSimpArgs false in
private theorem seed_ok : ProgramCorrect pipelineSeedTS pipelineSeedJS := by
  proveMethods

example : ¬ ProgramCorrect pipelineFaultTS pipelineFaultJS :=
  failed_at [0] 1 (by rfl')
example : ¬ ProgramCorrect pipelineSeedFaultTS pipelineSeedFaultJS :=
  failed_at [] 0 (by rfl')

-- The callback observes the original source and numeric index, even
-- after a filter discards earlier elements.
private def indexed : Callback Nat Error Int Int :=
  fun s arg => ⟨s + 1, .ok (arg.item + arg.index.asInt + arg.source.length)⟩

example : Methods.map indexed 0 [10, 20, 30] =
    ⟨⟨3, .ok [13, 24, 35]⟩, [0, 1, 2]⟩ := by rfl'

private def alternate : Callback Nat Error Int Primitive.Value :=
  fun s arg => ⟨s + 1, .ok (if arg.index.asInt % 2 = 0 then .num .negZero else .big 1)⟩

example : Methods.filter alternate 0 [1, 2, 3, 4] =
    ⟨⟨4, .ok [2, 4]⟩, [0, 1, 2, 3]⟩ := by rfl'

private def interrupted : Callback (List Int) Error Int Int :=
  fun seen arg => ⟨arg.item :: seen, if arg.item == 0 then .error .rangeError else .ok arg.item⟩

example : Methods.map interrupted [] [8, 3, 0, 9] =
    ⟨⟨[0, 3, 8], .error .rangeError⟩, [0, 1, 2]⟩ := by rfl'

example : reduceUnseeded (binary (· - · : Int → Int → Int)) () [] =
    ⟨⟨(), .error .typeError⟩, []⟩ := by rfl
example : reduceUnseeded (binary (· - · : Int → Int → Int)) () [10, 3, 1] =
    ⟨⟨(), .ok 6⟩, [1, 2]⟩ := by rfl

private def failing (arg : Argument Int) : Term Int :=
  if arg.item == 0 then Term.fail .divisor else Term.ret arg.item

example : (Methods.map (typedCallback failing) () [7, 0, 3]).result = .error .divisor := by
  rw [map_typed]
  rfl'
example : (Methods.filter (typedPredicate (fun a => Term.unary (failing a) (· > 0))) ()
    [2, -1, 0, 4]).calls = [0, 1, 2] := by rfl'

private def script (expr : String) : List Nat := letters
  ("export function f(xs, c) { return " ++ expr ++
   "; } function f_ensures(xs, c, r) { return r === xs.reduce((a,x) => a + x, 0n); }")

example : ["xs.reduce((a,x)=>a+x)", "xs.map(x=>x)", "xs.flatMap(x=>x).reduce((a,x)=>x,0n)",
    "xs.map(x=>x/c).reduce((a,x)=>x,0n)", "xs.filter(x=>x).reduce((a,x)=>x,0n)",
    "xs.filter(x=>this.v).reduce((a,x)=>x,0n)", "xs.map(xs=>xs).reduce((a,x)=>x,0n)",
    "xs.map(x=>other).reduce((a,x)=>x,0n)", "xs.map(c=>c).reduce((a,x)=>x,0n)",
    "xs.map((x,i)=>x).reduce((a,x)=>x,0n)", "xs.map(x=>x,c).reduce((a,x)=>a,0n)",
    "xs.map(x\n=>x).reduce((a,x)=>x,0n)", "xs.map(x=>x++).reduce((a,x)=>x,0n)",
    "xs.reduce((a,a)=>a,0n)", "xs.reduce((a,x)=>a+x,r)", "xs.reduce((a,x)=>a+x,0n,0n)"].all
    (fun expr => (readJS (script expr)).isNone) := by decide +kernel

example : readPair pipelineTS (letters "export function weighted(xs, factor) {
    return xs.map(x => x * factor).filter(x => x > 0n).reduce((a, x) => a + x, 0n);
}
function weighted_ensures(xs, factor, result) {
    return result === xs.reduce((sum, v) => v > 0n ? sum + v * factor : sum, 0n);
}") = none := by decide +kernel

example : readTS (letters "export function f(xs: readonly bigint[], c: bigint): bigint {
  return xs.reduce((a, x) => a + x, c);
} function f_ensures(xs: readonly bigint[], y: bigint): boolean {
  return y === xs.reduce((a,x) => a+x, 0n);
}") = none := by decide +kernel

end ECMA.Arrays.Methods.Tests
