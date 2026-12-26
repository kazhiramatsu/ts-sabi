import EcmaArraySearchRead

namespace ECMA.Arrays.Search.Tests
open Source Methods
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveSearch" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Search.verify
    · rfl'
    · rfl'
    · intro c x
      simp [Source.letters, Numeral.digit, ECMA.Arrays.Search.File.test,
        ECMA.Arrays.Search.File.expected, ECMA.Arrays.Search.Query.matches,
        ECMA.Arrays.Search.Method.stop, ECMA.Arrays.Search.Query.apply, ECMA.Arrays.Methods.close,
        ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
        ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, Option.guard] <;> grind))

private def arraySomeTS := letters "export function hasAbove(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x > c);
}

function hasAbove_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === !xs.every(x => x <= c);
}
"
private def arraySomeJS := letters "export function hasAbove(xs, c) {
    return xs.some(x => x > c);
}
function hasAbove_ensures(xs, c, result) {
    return result === !xs.every(x => x <= c);
}
"

private def arrayEveryTS := letters "export function nonzero(xs: readonly bigint[]): boolean {
    return xs.every(x => x !== 0n);
}

function nonzero_ensures(values: readonly bigint[], result: boolean): boolean {
    return result === (values.findIndex(v => v === 0n) === -1);
}
"
private def arrayEveryJS := letters "export function nonzero(xs) {
    return xs.every(x => x !== 0n);
}
function nonzero_ensures(values, result) {
    return result === (values.findIndex(v => v === 0n) === -1);
}
"

private def arrayFindTS := letters "export function hasRoot(values: readonly bigint[], n: bigint): boolean {
    return values.find(x => x * x === n) !== undefined;
}

function hasRoot_ensures(xs: readonly bigint[], target: bigint, result: boolean): boolean {
    return result === (xs.findLastIndex(y => target === y * y) >= 0);
}
"
private def arrayFindJS := letters "export function hasRoot(values, n) {
    return values.find(x => x * x === n) !== undefined;
}
function hasRoot_ensures(xs, target, result) {
    return result === (xs.findLastIndex(y => target === y * y) >= 0);
}
"

private def arrayLastMatchTS := letters "export function allInside(xs: readonly bigint[], bound: bigint): boolean {
    return xs.findLast(x => x < -bound || x > bound) === undefined;
}

function allInside_ensures(xs: readonly bigint[], b: bigint, result: boolean): boolean {
    return result === xs.every(y => -b <= y && y <= b);
}
"
private def arrayLastMatchJS := letters "export function allInside(xs, bound) {
    return xs.findLast(x => x < -bound || x > bound) === undefined;
}
function allInside_ensures(xs, b, result) {
    return result === xs.every(y => -b <= y && y <= b);
}
"

private def arrayQueryFaultTS := letters "export function mismatch(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x >= c);
}

function mismatch_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === !xs.every(v => v <= c);
}
"
private def arrayQueryFaultJS := letters "export function mismatch(xs, c) {
    return xs.some(x => x >= c);
}
function mismatch_ensures(xs, c, result) {
    return result === !xs.every(v => v <= c);
}
"

private def arrayEmptyFaultTS := letters "export function emptyCase(xs: readonly bigint[]): boolean {
    return xs.every(x => x === 1n);
}

function emptyCase_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.some(x => x === 1n);
}
"
private def arrayEmptyFaultJS := letters "export function emptyCase(xs) {
    return xs.every(x => x === 1n);
}
function emptyCase_ensures(xs, result) {
    return result === xs.some(x => x === 1n);
}
"

set_option linter.unusedSimpArgs false in
private theorem arraySome_ok : ProgramCorrect arraySomeTS arraySomeJS := by
  proveSearch

set_option linter.unusedSimpArgs false in
private theorem arrayEvery_ok : ProgramCorrect arrayEveryTS arrayEveryJS := by
  proveSearch

set_option linter.unusedSimpArgs false in
private theorem arrayFind_ok : ProgramCorrect arrayFindTS arrayFindJS := by
  proveSearch

set_option linter.unusedSimpArgs false in
private theorem arrayLastMatch_ok : ProgramCorrect arrayLastMatchTS arrayLastMatchJS := by
  proveSearch

example : ¬ ProgramCorrect arrayQueryFaultTS arrayQueryFaultJS :=
  failed_at [4] 4 (by rfl')
example : ¬ ProgramCorrect arrayEmptyFaultTS arrayEmptyFaultJS :=
  failed_at [] 0 (by rfl')

-- Commit each attempted test. Returning any truthy primitive suffices,
-- even for find. A zero throws if and only if the traversal reaches it.
private def observe : Predicate (List Int) Error Int := fun seen arg =>
  ⟨arg.item :: seen, if arg.item = 0 then .error .rangeError
    else if arg.item > 0 then .ok (.big 1) else .ok (.num .negZero)⟩

example : Methods.every observe [] [3, -7, 0] =
    ⟨⟨[-7, 3], .ok false⟩, [0, 1]⟩ := by rfl'
example : Methods.someIn observe [] [-2, 0, 7] =
    ⟨⟨[0, -2], .error .rangeError⟩, [0, 1]⟩ := by rfl'
example : Methods.find false observe [] [-3, 1, 0, 1] =
    ⟨⟨[1, -3], .ok (some 1)⟩, [0, 1]⟩ := by rfl'
example : Methods.find true observe [] [0, 1, -3] =
    ⟨⟨[1, -3], .ok (some 1)⟩, [2, 1]⟩ := by rfl'
example : Methods.findIndex true observe [] [-3, 1, 0, 1] =
    ⟨⟨[1], .ok (.fromBig 3)⟩, [3]⟩ := by rfl'
example : Methods.findIndex true observe [] [2, 0, -1] =
    ⟨⟨[0, -1], .error .rangeError⟩, [2, 1]⟩ := by rfl'
example : Methods.findIndex false observe [] [-1, -2] =
    ⟨⟨[-2, -1], .ok (.ord (-0x3ff0000000000000))⟩, [0, 1]⟩ := by rfl'
example : Methods.every observe [8] [] = ⟨⟨[8], .ok true⟩, []⟩ := by rfl
example : Methods.someIn observe [8] [] = ⟨⟨[8], .ok false⟩, []⟩ := by rfl

private def positive (arg : Argument Int) : Term Bool :=
  if arg.item = 0 then Term.fail .divisor else Term.ret (arg.item > 0)

example : (Methods.someIn (typedPredicate positive) () [7, 0]).result = .ok true := by
  rw [some_typed]
  rfl'
example : (Methods.findIndex false (typedPredicate positive) () [-1, 0, 3]).result =
    .error .divisor := by
  rw [findIndex_forward]
  rfl'

private def script (expr : String) : List Nat := letters
  ("export function f(xs, c) { return " ++ expr ++
   "; } function f_ensures(xs, c, r) { return r === xs.some(x => x > c); }")

example : ["xs.find(x=>x===c)", "xs.findIndex(x=>x===c)", "xs.any(x=>x===c)",
    "xs.find(x=>x===c) == undefined", "xs.find(x=>x===c) === null",
    "xs.findIndex(x=>x===c) > 0", "xs.findLastIndex(x=>x===c) === -1n",
    "xs.findIndex(x=>x===c) === -01", "xs.some(x=>x===c,c)", "xs.some(x=>x)",
    "xs.some(x=>x+1n)", "xs.every((x,i)=>x>0n)", "xs.some(x\n=>x===c)",
    "xs.some(x=>x> =c)", "xs.some(x=>x===this.c)", "xs.some(x=>x===r)",
    "xs.some(c=>c===0n)", "xs.some(xs=>xs===0n)", "xs.some(x=>x===other)",
    "xs.some(x=>x++===c)", "\nxs.some(x=>x===c)"].all
    (fun expr => (readJS (script expr)).isNone) := by decide +kernel

example : readPair arraySomeTS (script "xs.every(x=>x>c)") = none := by decide +kernel
example : readJS (letters "export function f(xs, undefined) {
    return xs.find(x => x > 0n) === undefined;
} function f_ensures(xs, c, r) { return r === xs.every(v => v <= 0n); }") = none := by
  decide +kernel

example : readTS (letters "export function f(xs: bigint[]): boolean {
    return xs.some(x => x > 0n);
} function f_ensures(xs: bigint[], r: boolean): boolean {
    return r === xs.some(x => x > 0n);
}") = none := by decide +kernel

end ECMA.Arrays.Search.Tests
