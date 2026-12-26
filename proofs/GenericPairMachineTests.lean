import GenericPairMachine

namespace ECMA.GenericPairs.Machine.Tests
open Source (letters)
open Primitive (Value)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def ts := letters r#"
export function present<T, U>(x: T | undefined, y: U): T | U {
    return x ?? y;
}
export function select<T, U>(x: T, y: U): T | U {
    return x && typeof y !== "undefined" ? y : x;
}"#
private def js := letters r#"
export function present(x, y) {
    return x ?? y;
}
export function select(x, y) {
    return x && typeof y !== "undefined" ? y : x;
}"#

private theorem seen : (readPair ts js).isSome = true := by rfl'
private def src := (readPair ts js).get seen
private theorem pair : Corresponds ts js src := readPair_iff.mp (Option.some_get seen).symm
private theorem linked : (attach src.scripts js).isSome = true := by rfl'
private def p := (attach src.scripts js).get linked
private theorem a : Attached ts js src p := (attached_iff pair).mp (Option.some_get linked).symm

example : Certified ts js := ⟨src, p, a, src.verify_iff.mp (by rfl')⟩
example : Purity.Certified p := a.bridge.certified
example : SatisfiesAt ts js src p 0 := a.satisfiesAt (by rfl')
example (v : Value) : Exports p [] (letters "present") [.undef, v] (.ok v) :=
  a.bridge.exports.mpr ⟨v, rfl, by rfl'⟩
example (v : Value) : Exports p [] (letters "present") [.num .negZero, v] (.ok (.num .negZero)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (v : Value) : Exports p [] (letters "select") [.num .nan, v] (.ok (.num .nan)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (k j : Nat) : Exports p [] (letters "select") [.sym k, .sym j] (.ok (.sym j)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (k : Nat) : Exports p [] (letters "select") [.sym k, .undef] (.ok (.sym k)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩

private def wrongTS := letters r#"
export function swap<T extends string, U extends string>(x: T, y: U): T {
    if (x && y) { return y as unknown as T; }
    return x;
}
export function keep<T, U>(x: T, y: U): T { return x; }
"#
private def wrongJS := letters r#"
export function swap(x, y) {
    if (x && y) { return y; }
    return x;
}
export function keep(x, y) { return x; }
"#

private theorem badPair : (readPair wrongTS wrongJS).isSome = true := by rfl'
private def fault := (readPair wrongTS wrongJS).get badPair
private theorem bad : Corresponds wrongTS wrongJS fault :=
  readPair_iff.mp (Option.some_get badPair).symm
private theorem connected : (attach fault.scripts wrongJS).isSome = true := by rfl'
private def m := (attach fault.scripts wrongJS).get connected
private theorem joined : Attached wrongTS wrongJS fault m :=
  (attached_iff bad).mp (Option.some_get connected).symm

private def w : Witness := ⟨.text, .text, true, true, .right⟩
private theorem hit : fault.verdicts[0]? = some (some w) := by rfl'
private theorem existsFn : fault.functions[0]?.isSome = true := by rfl'
private def swap := fault.functions[0]?.get existsFn
private theorem atZero : fault.functions[0]? = some swap := (Option.some_get existsFn).symm

example : SatisfiesAt wrongTS wrongJS fault m 1 := joined.satisfiesAt (by rfl')
example : ReplaysAt wrongTS wrongJS fault m 0 w :=
  joined.replaysAt hit ⟨.str [97], rfl⟩ ⟨.str [98], rfl⟩
example : ¬Certified wrongTS wrongJS := fun cert => bad.refutedProgram hit cert.correct
example : Purity.Always m 0 [.str [97], .str [98]] (.ok (.str [98])) :=
  (joined.replay atZero hit (x := .str [97]) (y := .str [98]) rfl rfl).2.2.1.pure

-- The executable relation checks both parameter names, all exports,
-- and which input is returned even when their observed tags coincide.
private def accepted (text : String) :=
  (attach [swap.body] (letters text)).isSome

example : accepted "export function swap(x, y) { return y; }" = false := by rfl'
example : accepted "export function swap(x, y) { return x; }" = false := by rfl'
example : accepted "export function swap(y, x) { if (x && y) { return y; } return x; }" =
    false := by rfl'
example : accepted "function swap(x, y) { if (x && y) { return y; } return x; }" = false := by rfl'
example : accepted "export function swap(x, y) { if (false) { return Math.abs(x); } return x; }" =
    false := by rfl'

private def attachJS (text : String) :=
  (readJS (letters text)).any fun scripts => (attach scripts (letters text)).isSome

example : attachJS "export function f(x, y) { return x || y; }" = true := by rfl'
example : attachJS "export function f(x, y) { return !(x || y) ? x : y; }" = true := by rfl'
example : attachJS "export function f(x, y) { if (x != null && y) { return y; } return x; }" =
    true := by rfl'

end ECMA.GenericPairs.Machine.Tests
