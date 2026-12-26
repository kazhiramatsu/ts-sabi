import GenericFunctionMachine

namespace ECMA.GenericFunctions.Machine.Tests
open Primitive (Value)
open Source (letters)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private def ts := letters r#"
export function id<T>(x: T): T {
    return x;
}
export function asBig<T extends string | bigint>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") { return x; }
    return null;
}
export function absent<A>(x: A | undefined): A | null {
    return x ?? null;
}"#

private def js := letters r#"
export function id(x) {
    return x;
}
export function asBig(x) {
    if (typeof x === "bigint") { return x; }
    return null;
}
export function absent(x) {
    return x ?? null;
}"#

private theorem goodPair : (readPair ts js).isSome = true := by rfl'
private def src := (readPair ts js).get goodPair
private theorem pair : Corresponds ts js src := readPair_iff.mp (Option.some_get goodPair).symm
private theorem linked : (attach src.scripts js).isSome = true := by rfl'
private def p := (attach src.scripts js).get linked
private theorem a : Attached ts js src p := (attached_iff pair).mp (Option.some_get linked).symm

example : Certified ts js := ⟨src, p, a, src.verify_iff.mp (by rfl')⟩
example : Purity.Certified p := a.bridge.certified
example : Bounded p := a.bridge.bounded
example : Scoped p := a.bridge.scoped
example : Purity.Isolated p := a.bridge.isolated
example (f : Proc) (hf : f ∈ p) (vs : List Value) (s : State) (path : Scope.Visited p f vs s) :
    Purity.external p s = false :=
  Purity.no_access a.bridge.closed a.bridge.scoped a.bridge.isolated hf path

-- Every primitive argument, including distinct symbols and both zeros.
example (v : Value) : Exports p [] (letters "id") [v] (.ok v) :=
  a.bridge.exports.mpr ⟨v, rfl, by rfl'⟩
example (n : Int) : Exports p [] (letters "asBig") [.big n] (.ok (.big n)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (s : List UInt16) : Exports p [] (letters "asBig") [.str s] (.ok .null) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example : Exports p [] (letters "absent") [.undef] (.ok .null) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (id : Nat) : Exports p [] (letters "absent") [.sym id] (.ok (.sym id)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example (v : Value) (c : Completion) : ¬Exports p [] (letters "private") [v] c := by
  intro hidden
  obtain ⟨_, _, hit⟩ := a.bridge.exports.mp hidden
  have missing : (readJS js).bind (fun code => invoke code (letters "private") (.prim v)) = none :=
    by rfl'
  rw [missing] at hit
  contradiction

private theorem first : src.functions[0]?.isSome = true := by rfl'
private def ident := src.functions[0]?.get first
private theorem firstAt : src.functions[0]? = some ident := (Option.some_get first).symm
example (v : Value) : Purity.Always p 0 [v] (.ok v) := by
  have ran := (a.execute firstAt v).pure
  have same : Overloads.Machine.result ident.body v = v := by rfl'
  rwa [same] at ran

example (t : Refinement) (within : Within ident.upper t) (v : Value)
    (input : ident.argument.Accepts t (.prim v)) :
    ∃ y, Execution ts js p 0 ident.body.name v y ∧ ident.result.Accepts t (.prim y) :=
  a.returnsAt firstAt (by rfl') t within v input

-- The machine and the generic reader agree on this implementation.
-- Its assertion nevertheless breaks the return type when T contains "b"
-- and omits "a". Verify that the independent machine returns "a".
private def wrongTS := letters r#"
export function replace<T extends string>(x: T): T {
    if (x) { return "a" as T; }
    return x;
}"#
private def wrongJS := letters r#"
export function replace(x) {
    if (x) { return "a"; }
    return x;
}"#
private theorem badPair : (readPair wrongTS wrongJS).isSome = true := by rfl'
private def fault := (readPair wrongTS wrongJS).get badPair
private theorem bad : Corresponds wrongTS wrongJS fault :=
  readPair_iff.mp (Option.some_get badPair).symm
private theorem connected : (attach fault.scripts wrongJS).isSome = true := by rfl'
private def m := (attach fault.scripts wrongJS).get connected
private theorem joined : Attached wrongTS wrongJS fault m :=
  (attached_iff bad).mp (Option.some_get connected).symm

private def w : Witness := ⟨.text, true, true, .text [97]⟩
private theorem hit : fault.verdicts[0]? = some (some w) := by rfl'
private theorem existsFn : fault.functions[0]?.isSome = true := by rfl'
private def replace := fault.functions[0]?.get existsFn
private theorem atZero : fault.functions[0]? = some replace := (Option.some_get existsFn).symm

example : SatisfiesAt ts js src p 0 := a.satisfiesAt (by rfl')
example : ReplaysAt wrongTS wrongJS fault m 0 w := joined.replaysAt hit ⟨_, rfl⟩
example : ¬Certified wrongTS wrongJS := fun cert => bad.refutedProgram hit cert.correct
example : Execution wrongTS wrongJS m 0 replace.body.name (.str [98]) (.str [97]) ∧
    ¬replace.result.Accepts w.inst (.prim (.str [97])) :=
  (joined.replay atZero hit (v := .str [98]) rfl).2.2
example : Purity.Always m 0 [.str [98]] (.ok (.str [97])) :=
  (joined.replay atZero hit (v := .str [98]) rfl).2.2.1.pure

-- A fresh parser result cannot conceal a changed branch or an extra
-- definition. Reject host access in dead code as well as live code.
private def single := [ident.body]
private def agrees (text : String) := (attach single (letters text)).isSome
example : agrees "export function id(x) { return x; }" = true := by rfl'
example : agrees "export function id(x) { return 1n; }" = false := by rfl'
example : agrees "export function id(x) { if (x === undefined) { return null; } return x; }" =
    false := by rfl'
example : agrees "export function id(x) { return x; } function extra(x) { return x; }" =
    false := by rfl'
example : agrees "function id(x) { return x; }" = false := by rfl'
example : agrees "export function id(x) { if (false) { return Number(x); } return x; }" =
    false := by rfl'

private def attachedJS (text : String) :=
  (readJS (letters text)).any fun scripts => (attach scripts (letters text)).isSome
example : attachedJS "export function f(x) { return !!x; }" = true := by rfl'
example : attachedJS "export function f(x) { return x ?? -1n; }" = true := by rfl'
example : attachedJS "export function f(x) { return x != null && typeof x !== 'object'; }" =
    true := by rfl'
set_option exponentiation.threshold 2048 in
example : attachedJS "export function f(x) { if (!x || typeof x !== 'symbol') { return 1; } return 0; }" =
    true := by rfl'
example : attachedJS "export function f(x) { return 'string' === typeof x; }" = true := by rfl'
example : attachedJS "export function f(x) { return undefined == x; }" = true := by rfl'

end ECMA.GenericFunctions.Machine.Tests
