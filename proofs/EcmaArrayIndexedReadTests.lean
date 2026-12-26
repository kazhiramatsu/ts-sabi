import EcmaArrayIndexedRead

namespace ECMA.Arrays.Indexed.Tests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveIndexed" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Indexed.verify
    · rfl'
    · intro c i x
      simp [Source.letters, Numeral.digit, Option.guard, ECMA.Arrays.Indexed.File.test, ECMA.Arrays.Indexed.File.expected,
        ECMA.Arrays.Indexed.applyStages, ECMA.Arrays.Indexed.Formula.value,
        ECMA.AsyncFunctions.Comparison.eval] <;> first | omega | grind))

private def indexedMapTS := letters "export function indexed(xs: readonly bigint[], delta: bigint): readonly bigint[] {
    return xs.map((x, i) => x + BigInt(i) + delta);
}

function indexed_ensures(xs: readonly bigint[], delta: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === xs[i] + BigInt(i) + delta);
}
"
private def indexedMapJS := letters "export function indexed(xs, delta) {
    return xs.map((x, i) => x + BigInt(i) + delta);
}
function indexed_ensures(xs, delta, result) {
    return result.length === xs.length && result.every((y, i) => y === xs[i] + BigInt(i) + delta);
}
"

private def indexedChainTS := letters "export function scale(values: readonly bigint[]): readonly bigint[] {
    return values.map((x, i) => x - BigInt(i)).map(x => x * 2n).map((x, i) => x + BigInt(i));
}

function scale_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((v, j) => v === 2n * xs[j] - BigInt(j));
}
"
private def indexedChainJS := letters "export function scale(values) {
    return values.map((x, i) => x - BigInt(i)).map(x => x * 2n).map((x, i) => x + BigInt(i));
}
function scale_ensures(xs, result) {
    return result.length === xs.length && result.every((v, j) => v === 2n * xs[j] - BigInt(j));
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

private def indexedFaultTS := letters "export function omitIndex(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map(v => v + c);
}

function omitIndex_ensures(xs: readonly bigint[], c: bigint, ys: readonly bigint[]): boolean {
    return ys.length === xs.length && ys.every((y, i) => y === xs[i] + c + BigInt(i));
}
"
private def indexedFaultJS := letters "export function omitIndex(xs, c) {
    return xs.map(v => v + c);
}
function omitIndex_ensures(xs, c, ys) {
    return ys.length === xs.length && ys.every((y, i) => y === xs[i] + c + BigInt(i));
}
"

private def indexedOrderFaultTS := letters "export function offset(xs: readonly bigint[]): readonly bigint[] {
    return xs.map((v, i) => v + BigInt(i)).map(v => v * 2n);
}

function offset_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((v, i) => v === xs[i] * 2n + BigInt(i));
}
"
private def indexedOrderFaultJS := letters "export function offset(xs) {
    return xs.map((v, i) => v + BigInt(i)).map(v => v * 2n);
}
function offset_ensures(xs, result) {
    return result.length === xs.length && result.every((v, i) => v === xs[i] * 2n + BigInt(i));
}
"

set_option linter.unusedSimpArgs false in
private theorem indexedMap_ok : ProgramCorrect indexedMapTS indexedMapJS := by
  proveIndexed

set_option linter.unusedSimpArgs false in
private theorem indexedChain_ok : ProgramCorrect indexedChainTS indexedChainJS := by
  proveIndexed

set_option linter.unusedSimpArgs false in
private theorem indexedBranch_ok : ProgramCorrect indexedBranchTS indexedBranchJS := by
  proveIndexed

example : ¬ ProgramCorrect indexedFaultTS indexedFaultJS :=
  failed_at [0, 0] 0 (by rfl')
example : ¬ ProgramCorrect indexedOrderFaultTS indexedOrderFaultJS :=
  failed_at [0, 0] 0 (by rfl')

private def identityMap : Formula := .input
private def plusIndex : Formula := .add .input .position

example : identityMap.check 0 [7, 9] [7] = .ok false := by rfl'
example : identityMap.check 0 [] [1] = .ok false := by rfl'
example : identityMap.check 0 [] [] = .ok true := by rfl'
example : plusIndex.check 0 [4, 7, 3] [4, 8, 5] = .ok true := by rfl'
example : plusIndex.check 0 [4, 7, 3] [4, 8, 3] = .ok false := by rfl'

private def script (body spec : String) : List Nat := letters
  ("export function f(xs,c){ return " ++ body ++
   "; } function f_ensures(xs,c,r){ return " ++ spec ++ "; }")

private def full := "r.length===xs.length && r.every((y,j)=>y===xs[j]+BigInt(j)+c)"
private def good := "xs.map((x,i)=>x+BigInt(i)+c)"

example : (readJS (script good full)).isSome := by decide +kernel

example : ["xs", "xs.filter(x=>x>c)", "xs.map((x,i)=>x+i)", "xs.map((x,i)=>x+BigInt(c))",
    "xs.map((x,i)=>xs[i])", "xs.map((x,i)=>x+BigInt(i+1))", "xs.map((x,i)=>f(x,i))",
    "xs.map((x,i)=>x/BigInt(i))", "xs.map((x,i)=>x+BigInt(i),c)", "xs.map((x,i)=>x+BigInt(j))",
    "xs.map((c,i)=>c)", "xs.map((x,x)=>x)", "xs.map((x,BigInt)=>x+BigInt(BigInt))",
    "xs.map((x,i)\n=>x)", "xs.map((x,i)=>++x)", "xs.map(x=>x+other)"].all
      (fun body => (readJS (script body full)).isNone) := by decide +kernel

example : ["r.every((y,j)=>y===xs[j])", "r.length===xs.length || r.every((y,j)=>y===xs[j])",
    "r.length===xs.length && r.every((y,j)=>y===xs[0])",
    "r.length===xs.length && r.every((y,j)=>y===xs[j+1])",
    "r.length===xs.length && r.every((y,j)=>y===r[j])",
    "r.length===xs.length && r.every((y,j)=>y===y)",
    "r.length===xs.length && r.every((y,j)=>y===xs[j]+BigInt(i))",
    "r.length===xs.length && xs.every((y,j)=>y===xs[j])",
    "r.length===r.length && r.every((y,j)=>y===xs[j])",
    "r.length===xs.length && r.every((y,j)=>y==xs[j])"].all
      (fun spec => (readJS (script good spec)).isNone) := by decide +kernel

example : readJS (letters "export function BigInt(xs) {
    return xs.map((x,i) => x + BigInt(i));
} function BigInt_ensures(xs,r) {
    return r.length === xs.length && r.every((y,j) => y === xs[j] + BigInt(j));
}") = none := by decide +kernel

example : readPair indexedMapTS (letters "export function indexed(xs, delta) {
    return xs.map((x, i) => x - BigInt(i) + delta);
} function indexed_ensures(xs, delta, result) {
    return result.length === xs.length && result.every((y,i) => y === xs[i] + BigInt(i) + delta);
}") = none := by decide +kernel

end ECMA.Arrays.Indexed.Tests
