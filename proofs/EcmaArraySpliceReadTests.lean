import EcmaArraySpliceRead

namespace ECMA.Arrays.Sparse.Splice.Tests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveSplice" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Sparse.Splice.verify
    · rfl'
    · rfl'
    · first | (left; rfl') | (right; rfl')
    · intro c
      simp [Source.letters, Numeral.digit, Option.guard, ECMA.Arrays.Sparse.Splice.Patch.values,
        ECMA.Arrays.Indexed.Formula.value] <;> first | omega | grind))

private def spliceReplaceTS := letters "export function replaceTwo(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.splice(1, 2, c + 1n);
    return out;
}

function replaceTwo_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), 1n + c, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def spliceReplaceJS := letters "export function replaceTwo(xs, c) {
    const out = [...xs];
    out.splice(1, 2, c + 1n);
    return out;
}
function replaceTwo_ensures(xs, c, result) {
    const expected = [...xs.slice(0, 1), 1n + c, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def splicePairTS := letters "export function changePair(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSpliced(2, 2, -c, c * 2n);
}

function changePair_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 2), -c, c + c, ...xs.slice(4)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def splicePairJS := letters "export function changePair(xs, c) {
    return xs.toSpliced(2, 2, -c, c * 2n);
}
function changePair_ensures(xs, c, result) {
    const expected = [...xs.slice(0, 2), -c, c + c, ...xs.slice(4)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def spliceDeleteTS := letters "export function removeFirst(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    out.splice(0, 3);
    return out;
}

function removeFirst_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 0), ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def spliceDeleteJS := letters "export function removeFirst(xs) {
    const out = [...xs];
    out.splice(0, 3);
    return out;
}
function removeFirst_ensures(xs, result) {
    const expected = [...xs.slice(0, 0), ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def spliceIdentityTS := letters "export function identity(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSpliced(1, 0);
}

function identity_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 3), ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def spliceIdentityJS := letters "export function identity(xs) {
    return xs.toSpliced(1, 0);
}
function identity_ensures(xs, result) {
    const expected = [...xs.slice(0, 3), ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def spliceValueFaultTS := letters "export function badValue(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSpliced(1, 2, c);
}

function badValue_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), c + 1n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def spliceValueFaultJS := letters "export function badValue(xs, c) {
    return xs.toSpliced(1, 2, c);
}
function badValue_ensures(xs, c, result) {
    const expected = [...xs.slice(0, 1), c + 1n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def spliceStartFaultTS := letters "export function badStart(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    out.splice(0, 1);
    return out;
}

function badStart_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), ...xs.slice(2)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def spliceStartFaultJS := letters "export function badStart(xs) {
    const out = [...xs];
    out.splice(0, 1);
    return out;
}
function badStart_ensures(xs, result) {
    const expected = [...xs.slice(0, 1), ...xs.slice(2)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

private def spliceCountFaultTS := letters "export function badCount(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSpliced(0, 2);
}

function badCount_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 0), ...xs.slice(1)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"
private def spliceCountFaultJS := letters "export function badCount(xs) {
    return xs.toSpliced(0, 2);
}
function badCount_ensures(xs, result) {
    const expected = [...xs.slice(0, 0), ...xs.slice(1)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
"

set_option linter.unusedSimpArgs false in
private theorem spliceReplace_ok : ProgramCorrect spliceReplaceTS spliceReplaceJS := by
  proveSplice

set_option linter.unusedSimpArgs false in
private theorem splicePair_ok : ProgramCorrect splicePairTS splicePairJS := by
  proveSplice

set_option linter.unusedSimpArgs false in
private theorem spliceDelete_ok : ProgramCorrect spliceDeleteTS spliceDeleteJS := by
  proveSplice

set_option linter.unusedSimpArgs false in
private theorem spliceIdentity_ok : ProgramCorrect spliceIdentityTS spliceIdentityJS := by
  proveSplice

private theorem wrong_value : ¬ ProgramCorrect spliceValueFaultTS spliceValueFaultJS := by
  apply failed_at [] 0
  rfl'

private theorem wrong_start : ¬ ProgramCorrect spliceStartFaultTS spliceStartFaultJS := by
  apply failed_at [0] 0
  rfl'

private theorem wrong_count : ¬ ProgramCorrect spliceCountFaultTS spliceCountFaultJS := by
  apply failed_at [0,0] 0
  rfl'

example : (readPair spliceValueFaultTS spliceValueFaultJS).bind (fun f => f.output [] 0)
    = some [0] := by rfl'
example : (readPair spliceStartFaultTS spliceStartFaultJS).bind (fun f => f.output [0] 0)
    = some [] := by rfl'
example : (readPair spliceCountFaultTS spliceCountFaultJS).bind (fun f => f.output [0,0] 0)
    = some [] := by rfl'
example : (readPair spliceReplaceTS spliceReplaceJS).bind (fun f => f.output [1,2,3,4] 8)
    = some [1,9,4] := by rfl'
open Primitive

private def hole := ((copy [1,2,3,4]).erase (.nat 1)).state
private def shifted := splice hole (args 0 1 [])
private def freshCopy := toSpliced hole (args 0 1 [])

example : shifted.state.length = 3 ∧ shifted.state.has (.nat 0) = false ∧
    shifted.state.get (.nat 1) = .big 3 ∧ shifted.state.get (.nat 2) = .big 4 := by
  exact ⟨by rfl', by rfl', by rfl', by rfl'⟩

example : (freshCopy.result.toOption.map (fun s => (s.length, s.has (.nat 0), s.get (.nat 0)))) =
    some (3,true,Value.undef) := by rfl'

example : ((splice hole (args 1 2 [])).result.toOption.map (fun s =>
    (s.length, s.has (.nat 0), s.get (.nat 1)))) = some (2,false, Value.big 3) := by rfl'

private def pinned := (copy [1,2,3]).pin (.nat 2)
private def stopped := splice pinned (args 0 1 [])
example : stopped.result = .error .typeError ∧ stopped.state.length = 3 ∧
    stopped.state.get (.nat 0) = .big 2 ∧ stopped.state.get (.nat 1) = .big 3 ∧
    stopped.state.get (.nat 2) = .big 3 := by
  exact ⟨by rfl', by rfl', by rfl', by rfl', by rfl'⟩

private def fixed := { copy [1,2,3] with writable := false }
private def replaced := splice fixed (args 1 1 [9])
example : replaced.result = .error .typeError ∧ replaced.state.get (.nat 1) = .big 9 := by
  exact ⟨by rfl',by rfl'⟩

private def full := ((Iteration.blank maxLength).write (.nat (maxLength - 1)) (.big 31)).state
private def growth := args (maxLength-1) 0 [7]
private def failedGrowth := splice full growth
example : failedGrowth.result = .error .rangeError ∧
    failedGrowth.state.get (.nat maxLength) = .big 31 ∧
    failedGrowth.state.get (.nat (maxLength-1)) = .big 7 := by
  exact ⟨by rfl', by rfl', by rfl'⟩
example : toSpliced full growth = ⟨full, .error .rangeError⟩ := by rfl'

example : (splice hole .omitted).state.length = 4 := by rfl'
example : (splice hole (.fromIndex (.fromBig 1))).state.length = 1 := by rfl'
example : (splice hole (.replace (.fromBig 1) .nan [])).state.length = 4 := by rfl'

private def script (body ref : String) := letters
  ("export function f(xs,c){" ++ body ++ "} function f_ensures(xs,c,r){const expected=" ++ ref ++
   "; return r.length===expected.length&&r.every((y,i)=>y===expected[i]);}")

private def good := "return xs.toSpliced(1,2,c);"
private def reference := "[...xs.slice(0,1),c,...xs.slice(3)]"

example : (readJS (script good reference)).isSome := by decide +kernel
example : ["return xs.splice(1,2,c);", "return xs.toSpliced(1,0,c);",
    "return xs.toSpliced(1,1,c,c);", "return xs.toSpliced(1,1,c+1);",
    "return xs.toSpliced(4294967295,1,c);", "return xs.toSpliced(1,-1);",
    "return xs.toSpliced(01,2,c);","return xs.toSpliced(1.5,2,c);",
    "return xs.toSpliced(c,2,c);", "return xs.toSpliced(1,2,other);",
    "return xs.toSpliced(1,2,++c);", "return xs.toSpliced(1,2,xs[0]);",
    "return\nxs.toSpliced(1,2,c);", "const a=[...xs];a.splice(1,2,c);return xs;",
    "const a=[...xs];xs.splice(1,2,c);return a;", "const c=[...xs];c.splice(1,2,c);return c;"].all
    (fun body => (readJS (script body reference)).isNone) := by decide +kernel

example : ["[...xs.slice(1,2),c,...xs.slice(3)]", "[...xs.slice(0,2),c,...xs.slice(1)]",
    "[...xs.slice(0,1),c,...xs.slice(1)]", "[...xs.slice(0,1),c,...r.slice(3)]",
    "[...xs.slice(0,1),c,...xs.slice(3,4)]", "[...xs.slice(0,1),c,...xs.splice(3)]",
    "[. ..xs.slice(0,1),c,...xs.slice(3)]", "[...xs.slice(0,1),r[1],...xs.slice(3)]"].all
    (fun ref => (readJS (script good ref)).isNone) := by decide +kernel

example : readPair spliceReplaceTS (letters "export function replaceTwo(xs, c) {
    const out = [...xs];
    out.splice(2, 2, c + 1n);
    return out;
}
function replaceTwo_ensures(xs, c, result) {
    const expected = [...xs.slice(0, 1), 1n + c, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}") = none := by decide +kernel

end ECMA.Arrays.Sparse.Splice.Tests
