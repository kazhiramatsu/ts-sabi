import EcmaArrayStackRead

namespace ECMA.Arrays.Sparse.Stack.Tests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveStack" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Sparse.Stack.verify
    · rfl'
    · intro c x
      simp [Source.letters, Numeral.digit, Option.guard, ECMA.Arrays.Sparse.Stack.File.value,
        ECMA.Arrays.Sparse.Stack.File.expected, ECMA.Arrays.Indexed.Formula.value] <;> first | omega | grind
    · intro c
      simp [Source.letters, Numeral.digit, Option.guard, ECMA.Arrays.Sparse.Stack.File.value,
        ECMA.Arrays.Sparse.Stack.File.expected, ECMA.Arrays.Indexed.Formula.value] <;> first | omega | grind))

private def stackReplaceTS := letters "export function replaceLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.pop();
    out.push(c);
    return out;
}

function replaceLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === c : y === xs[i]);
}
"
private def stackReplaceJS := letters "export function replaceLast(xs, c) {
    const out = [...xs];
    out.pop();
    out.push(c);
    return out;
}
function replaceLast_ensures(xs, c, result) {
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === c : y === xs[i]);
}
"

private def stackUpdateTS := letters "export function incrementLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}

function incrementLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === c + prev : y === xs[i]);
}
"
private def stackUpdateJS := letters "export function incrementLast(xs, c) {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}
function incrementLast_ensures(xs, c, result) {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === c + prev : y === xs[i]);
}
"

private def stackDoubleTS := letters "export function doubleLast(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? -1n;
    out.push(old * 2n);
    return out;
}

function doubleLast_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? -1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + prev : y === xs[i]);
}
"
private def stackDoubleJS := letters "export function doubleLast(xs) {
    const out = [...xs];
    const old = out.pop() ?? -1n;
    out.push(old * 2n);
    return out;
}
function doubleLast_ensures(xs, result) {
    const prev = xs.at(-1) ?? -1n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev + prev : y === xs[i]);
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

private def stackUpdateFaultTS := letters "export function wrongLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}

function wrongLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev * 2n + c : y === xs[i]);
}
"
private def stackUpdateFaultJS := letters "export function wrongLast(xs, c) {
    const out = [...xs];
    const old = out.pop() ?? 0n;
    out.push(old + c);
    return out;
}
function wrongLast_ensures(xs, c, result) {
    const prev = xs.at(-1) ?? 0n;
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === prev * 2n + c : y === xs[i]);
}
"

set_option linter.unusedSimpArgs false in
private theorem stackReplace_ok : ProgramCorrect stackReplaceTS stackReplaceJS := by
  proveStack

set_option linter.unusedSimpArgs false in
private theorem stackUpdate_ok : ProgramCorrect stackUpdateTS stackUpdateJS := by
  proveStack

set_option linter.unusedSimpArgs false in
private theorem stackDouble_ok : ProgramCorrect stackDoubleTS stackDoubleJS := by
  proveStack

private theorem wrong_empty : ¬ ProgramCorrect stackDefaultFaultTS stackDefaultFaultJS := by
  apply failed_at [] 0
  rfl'

private theorem wrong_update : ¬ ProgramCorrect stackUpdateFaultTS stackUpdateFaultJS := by
  apply failed_at [1] 0
  rfl'

example : (readPair stackDefaultFaultTS stackDefaultFaultJS).bind (fun f => f.output [] 0)
    = some [0] := by rfl'
example : (readPair stackUpdateFaultTS stackUpdateFaultJS).bind (fun f => f.output [1] 0)
    = some [1] := by rfl'
example : (readPair stackUpdateTS stackUpdateJS).bind (fun f => f.output [1,4,-1] 3)
    = some [1,4,2] := by rfl'

open Primitive

private def fixed := { copy [4,5] with writable := false }
private def lossy := pop fixed
example : lossy.result = .error .typeError ∧ lossy.state.length = 2 ∧
    lossy.state.has (.nat 1) = false ∧ lossy.state.get (.nat 0) = .big 4 :=
  ⟨rfl,rfl,rfl,rfl⟩

private def pinned := (copy [4,5]).pin (.nat 1)
example : pop pinned = ⟨pinned,.error .typeError⟩ := by rfl
example : push fixed [] = ⟨fixed,.error .typeError⟩ := by rfl

private def nearFull := Iteration.blank 4294967294
private def overflow := push nearFull [.big 6,.big 7,.big 8]
example : overflow.result = .error .rangeError ∧ overflow.state.length = maxLength ∧
    overflow.state.get (.nat 4294967294) = .big 6 ∧
    overflow.state.get (.nat 4294967295) = .big 7 ∧
    overflow.state.get (.nat 4294967296) = .big 8 := by
  exact ⟨by rfl', rfl, rfl, rfl, rfl⟩

private def blocked := nearFull.put (.nat maxLength) { value := .big 1, writable := false }
private def partialWrites := push blocked [.big 6,.big 7,.big 8]
example : partialWrites.result = .error .typeError ∧ partialWrites.state.length = maxLength ∧
    partialWrites.state.get (.nat 4294967294) = .big 6 ∧
    partialWrites.state.get (.nat 4294967295) = .big 1 ∧
    partialWrites.state.has (.nat 4294967296) = false := ⟨rfl,rfl,rfl,rfl,rfl⟩

private def script (action spec : String) : List Nat := letters
  ("export function f(xs,c) { const a = [...xs]; " ++ action ++
    " } function f_ensures(xs,c,r) { " ++ spec ++ " }")

private def good := "const old=a.pop()??0n; a.push(old+c); return a;"
private def spec := "const prev=xs.at(-1)??0n; return r.length===(xs.length===0?1:xs.length)&&r.every((y,i)=>i===r.length-1?y===prev+c:y===xs[i]);"

example : (readJS (script good spec)).isSome := by decide +kernel

example : ["a.push(c); a.pop(); return a;", "a.pop(); a.push(c,c); return a;",
    "a.pop(); xs.push(c); return a;", "xs.pop(); a.push(c); return a;",
    "a.pop(); a.push(c); return xs;", "a.pop(); a.push(c); return\na;",
    "a.pop(); a.push(a.pop()); return a;", "a.pop(); a.push(outside); return a;",
    "const c=a.pop()??0n; a.push(c); return a;",
    "const a=a.pop()??0n; a.push(a); return a;",
    "const old=a.pop()||5n; a.push(old); return a;",
    "const old=a.pop()? ?5n; a.push(old); return a;",
    "const old=a.pop()??c; a.push(old); return a;",
    "const old=a.pop()??0n; a.push(old++); return a;"].all
    (fun body => (readJS (script body spec)).isNone) := by decide +kernel

example : ["return true;",
    "return r.length===xs.length&&r.every((y,i)=>i===r.length-1?y===c:y===xs[i]);",
    "return r.length===(xs.length===0?1:xs.length)&&r.every((y,i)=>i===xs.length-1?y===c:y===xs[i]);",
    "return r.length===(xs.length===0?1:xs.length)&&r.every((y,i)=>i===r.length-1?y===c:y===r[i]);",
    "return r.length===(xs.length===0?1:xs.length)&&r.every((y,i)=>i===r.length-1?y===c:y===xs[i+1]);",
    "return r.length===(xs.length===0?1:xs.length)&&r.every((y,i)=>i===r.length-1?y==c:y===xs[i]);",
    "return r.length===(xs.length===0?1:xs.length)&&r.every((c,i)=>i===r.length-1?c===c:c===xs[i]);",
    "const prev=xs.at(0)??0n; return r.length===(xs.length===0?1:xs.length)&&r.every((y,i)=>i===r.length-1?y===prev:y===xs[i]);"].all
    (fun bad => (readJS (script good bad)).isNone) := by decide +kernel

example : readPair stackDefaultFaultTS stackUpdateJS = none := by decide +kernel

example : readPair stackReplaceTS (letters "export function replaceLast(xs, c) {
    const out = [...xs];
    out.pop();
    out.push(-c);
    return out;
}
function replaceLast_ensures(xs, c, result) {
    return result.length === (xs.length === 0 ? 1 : xs.length)
        && result.every((y, i) => i === result.length - 1 ? y === c : y === xs[i]);
}") = none := by decide +kernel

end ECMA.Arrays.Sparse.Stack.Tests
