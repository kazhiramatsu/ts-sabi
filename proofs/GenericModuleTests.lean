import GenericModuleMachine

namespace ECMA.GenericModules.Tests
open Source (letters)
open Primitive (Value)
open ECMA.Assertions (Input)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def ts := letters r#"export function id<T>(value: T): T {
    return value;
}

export function coalesce<T, U>(x: T | undefined, y: U): T | U {
    return x ?? y;
}

export function asBig<T extends string | bigint>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}

export function choose<T, U>(x: T, y: U): T | U {
    if (x && typeof y !== "undefined") {
        return y;
    }
    return x;
}
"#
private def js := letters r#"export function id(value) {
    return value;
}
export function coalesce(x, y) {
    return x ?? y;
}
export function asBig(x) {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}
export function choose(x, y) {
    if (x && typeof y !== "undefined") {
        return y;
    }
    return x;
}
"#

private theorem seen : (readPair ts js).isSome = true := by rfl'
private def good := (readPair ts js).get seen
private theorem matched : Corresponds ts js good := readPair_iff.mp (Option.some_get seen).symm
private theorem approved : good.verdicts.all Option.isNone = true := by rfl'
private theorem connected : (Machine.attach good.scripts js).isSome = true := by rfl'
private def p := (Machine.attach good.scripts js).get connected
private theorem a : Machine.Attached ts js good p :=
  (Machine.attached_iff matched).mp (Option.some_get connected).symm

example : TypeCorrect ts := matched.parsed.allProved approved
example : ProgramCorrect ts js := matched.allProved approved
example : Machine.Certified ts js := ⟨good, p, a, good.verify_iff.mp approved⟩
example : Purity.Certified p := a.bridge.certified
example : Reader.Covered Reader.declaration ts good.functions := matched.covered.1
example : Reader.Covered Reader.definition js good.scripts := matched.covered.2
example : good.names = ["id", "coalesce", "asBig", "choose"].map letters := by rfl'
example : good.arities = [1, 2, 1, 2] := by rfl'
example : 1 ∈ good.arities ∧ 2 ∈ good.arities := matched.parsed.mixed

-- Even outside the declared domains, the independent JS machine initializes
-- missing arguments to undefined and disregards surplus values.
example : Exports p [] (letters "id") [] (.ok .undef) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (x : Value) (tail : List Value) : Exports p [] (letters "id") (x :: tail) (.ok x) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example : Exports p [] (letters "coalesce") [.null] (.ok .undef) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (y : Value) (tail : List Value) :
    Exports p [] (letters "coalesce") (.undef :: y :: tail) (.ok y) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (n : Int) : Exports p [] (letters "asBig") [.big n, .undef] (.ok (.big n)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (k j : Nat) : Exports p [] (letters "choose") [.sym k, .sym j] (.ok (.sym j)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩

private def faultTS := letters r#"export function swapped<T extends string, U extends string>(x: T, y: U): T {
    if (x && y) {
        return y as unknown as T;
    }
    return x;
}

export function overwrite<T extends bigint>(value: T): T {
    return 1n as T;
}

export function first<T, U>(x: T, y: U): T {
    return x;
}

export function unchanged<T>(value: T): T {
    return value;
}
"#
private def faultJS := letters r#"export function swapped(x, y) {
    if (x && y) {
        return y;
    }
    return x;
}
export function overwrite(value) {
    return 1n;
}
export function first(x, y) {
    return x;
}
export function unchanged(value) {
    return value;
}
"#

private theorem checked : (readPair faultTS faultJS).isSome = true := by rfl'
private def bad := (readPair faultTS faultJS).get checked
private theorem pair : Corresponds faultTS faultJS bad :=
  readPair_iff.mp (Option.some_get checked).symm
private theorem linked : (Machine.attach bad.scripts faultJS).isSome = true := by rfl'
private def m := (Machine.attach bad.scripts faultJS).get linked
private theorem b : Machine.Attached faultTS faultJS bad m :=
  (Machine.attached_iff pair).mp (Option.some_get linked).symm

private def swap : Witness := .pair ⟨.text, .text, true, true, .right⟩
private def overwrite : Witness := .unary ⟨.zeroBig, false, true, .big 1⟩
private theorem hit1 : bad.verdicts[0]? = some (some swap) := by rfl'
private theorem hit2 : bad.verdicts[1]? = some (some overwrite) := by rfl'
private theorem ok1 : bad.verdicts[2]? = some none := by rfl'
private theorem ok2 : bad.verdicts[3]? = some none := by rfl'

example : bad.arities = [2, 1, 2, 1] := by rfl'
example : CounterexampleAt faultTS faultJS bad 0 swap := pair.exposesAt hit1
example : TypeCounterexampleAt faultTS bad 1 overwrite := pair.parsed.exposesAt hit2
example : ¬TypeCorrect faultTS := pair.parsed.refutedProgram hit1
example : ¬ProgramCorrect faultTS faultJS := pair.refutedProgram hit2
example : ¬Machine.Certified faultTS faultJS := fun cert => pair.refutedProgram hit1 cert.correct
example : Machine.ReplaysAt faultTS faultJS bad m 0 swap :=
  b.replaysAt hit1 ⟨[.str [97], .str [98]], rfl⟩
example : Machine.ReplaysAt faultTS faultJS bad m 1 overwrite :=
  b.replaysAt hit2 ⟨[.big 0], rfl⟩
example : Machine.SatisfiesAt faultTS faultJS bad m 2 := b.satisfiesAt ok1
example : Machine.SatisfiesAt faultTS faultJS bad m 3 := b.satisfiesAt ok2
example : CorrectAt faultTS faultJS bad 2 := pair.correctAt ok1
example : TypeCorrectAt faultTS bad 3 := pair.parsed.correctAt ok2

private def unary := "export function f<T>(x: T): T { return x; }"
private def binary := "export function g<A, B>(a: A, b: B): A | B { return a || b; }"
private def jsOne := "export function f(x) { return x; }"
private def jsTwo := "export function g(a, b) { return a || b; }"
private def source (text : String) := (readTS (letters text)).isSome
private def emitted (text : String) := (readJS (letters text)).isSome
private def agrees (text : String) :=
  (readPair (letters (unary ++ binary)) (letters text)).isSome

-- The arity-specific entry points remain responsible for uniform files.
example : source unary = false := by rfl'
example : source binary = false := by rfl'
example : emitted jsOne = false := by rfl'
example : emitted jsTwo = false := by rfl'
example : source (binary ++ unary) = true := by rfl'
example : agrees (jsOne ++ jsTwo) = true := by rfl'
example : agrees (jsTwo ++ jsOne) = false := by rfl'
example : agrees (jsOne ++ "export function g(a, b) { return b || a; }") = false := by rfl'
example : agrees (jsOne ++ jsTwo ++ "export function h(z) { return z; }") = false := by rfl'
example : source (unary ++ "const hidden = 0;" ++ binary) = false := by rfl'
example : emitted (jsOne ++ jsTwo ++ "hidden();") = false := by rfl'
example : emitted ("sideEffect();" ++ jsTwo ++ jsOne) = false := by rfl'
example : emitted (jsOne ++ "function h(z) { return z; }" ++ jsTwo) = false := by rfl'
example : emitted (jsOne ++ "export function f(a, b) { return b; }") = false := by rfl'
example : emitted (jsOne ++ "export function g(a, b) { return a ? ? b; }") = false := by rfl'
example : emitted (jsTwo ++ "export function f(x) { return\r\nx; }") = false := by rfl'
example : source (binary ++ "export function f<T>(x: T): T { return x\nas T; }") = false := by rfl'
example : emitted (jsOne ++ "export function g(a, b) { return b as T; }") = false := by rfl'

-- A string containing an unbalanced brace and apparent export stays one
-- quoted token. Nested blocks in a body are not declaration boundaries.
example : emitted (jsTwo ++
    "export function message(x) { return '} export function extra() { return x; }}'; }") =
    true := by rfl'
example : emitted (jsTwo ++
    "export function f(x) { if (x) { return x; } else { return null; } }") = true := by rfl'

end ECMA.GenericModules.Tests
