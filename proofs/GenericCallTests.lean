import GenericCallMachine

namespace ECMA.GenericCalls.Tests
open Source (letters)
open Primitive (Value)
open ECMA.Assertions (Input)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def ts := letters r#"export function twice<A>(first: A): A {
    return wrap(first);
}

export function identity<T>(x: T): T {
    return x;
}

export function wrap<U>(value: U): U {
    return identity(value);
}

export function asBig<T extends string | bigint>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}

export function forwarded<K extends bigint>(value: K): bigint | null {
    return asBig(value);
}
"#
private def js := letters r#"export function twice(first) {
    return wrap(first);
}
export function identity(x) {
    return x;
}
export function wrap(value) {
    return identity(value);
}
export function asBig(x) {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}
export function forwarded(value) {
    return asBig(value);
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
example : GenericModules.Reader.Covered Reader.declaration ts good.declarations := matched.covered.1
example : GenericModules.Reader.Covered Reader.definition js good.scripts := matched.covered.2
example : good.names = ["twice", "identity", "wrap", "asBig", "forwarded"].map letters := by rfl'

-- Forward references and renamed binders. A two-edge chain reaches the
-- same value for arbitrary arguments, including opaque references.
example (x : Input) : invoke good.scripts (letters "twice") x = some x := by rfl'
example (x : Value) : Exports p [] (letters "twice") [x] (.ok x) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example : Exports p [] (letters "twice") [] (.ok .undef) :=
  a.bridge.exportsArgs.mpr ⟨_, rfl, by rfl'⟩
example (x : Value) (tail : List Value) :
    Exports p [] (letters "twice") (x :: tail) (.ok x) :=
  a.bridge.exportsArgs.mpr ⟨_, rfl, by rfl'⟩
example (n : Int) : Exports p [] (letters "forwarded") [.big n] (.ok (.big n)) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example : Exports p [] (letters "asBig") [.str []] (.ok .null) :=
  a.bridge.exports.mpr ⟨_, rfl, by rfl'⟩
example : ∃ f g, p[0]? = some f ∧ findProc p [] (letters "wrap") = some g ∧
    ∀ v c, Red p (start f [v]) c ↔ Red p (start g [v]) c :=
  a.bridge.forward (s := (good.scripts[0]?).get (by rfl')) (by rfl') (by rfl')

private def faultTS := letters r#"export function through<T extends bigint>(x: T): T {
    return wrap(x);
}

export function forged<T extends bigint>(x: T): T {
    return 1n as T;
}

export function wrap<U extends bigint>(value: U): U {
    return forged(value);
}

export function broad<A extends bigint>(x: A): bigint {
    return forged(x);
}

export function keep<T>(x: T): T {
    return x;
}
"#
private def faultJS := letters r#"export function through(x) {
    return wrap(x);
}
export function forged(x) {
    return 1n;
}
export function wrap(value) {
    return forged(value);
}
export function broad(x) {
    return forged(x);
}
export function keep(x) {
    return x;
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

private def forged : Witness := ⟨.zeroBig, false, true, .big 1⟩
private theorem hit0 : bad.verdicts[0]? = some (some forged) := by rfl'
private theorem hit1 : bad.verdicts[1]? = some (some forged) := by rfl'
private theorem hit2 : bad.verdicts[2]? = some (some forged) := by rfl'
private theorem ok3 : bad.verdicts[3]? = some none := by rfl'
private theorem ok4 : bad.verdicts[4]? = some none := by rfl'

-- The same bad witness at all three sites is a consequence of the link
-- and compatible signatures. The fourth function promises only bigint.
example : bad.verdicts[0]? = bad.verdicts[2]? :=
  pair.parsed.propagates (caller := (bad.functions[0]?).get (by rfl'))
    (callee := (bad.functions[2]?).get (by rfl')) (by rfl') (by rfl')
    (by rfl') (by rfl') (by rfl') (by rfl')
example : CounterexampleAt faultTS faultJS bad 0 forged := pair.exposesAt hit0
example : TypeCounterexampleAt faultTS bad 1 forged := pair.parsed.exposesAt hit1
example : ¬TypeCorrect faultTS := pair.parsed.refutedProgram hit2
example : ¬ProgramCorrect faultTS faultJS := pair.refutedProgram hit0
example : ¬Machine.Certified faultTS faultJS := fun cert => pair.refutedProgram hit1 cert.correct
example : Machine.ReplaysAt faultTS faultJS bad m 0 forged := b.replaysAt hit0 ⟨.big 0, rfl⟩
example : Machine.ReplaysAt faultTS faultJS bad m 1 forged := b.replaysAt hit1 ⟨.big 0, rfl⟩
example : Machine.ReplaysAt faultTS faultJS bad m 2 forged := b.replaysAt hit2 ⟨.big 0, rfl⟩
example : Machine.SatisfiesAt faultTS faultJS bad m 3 := b.satisfiesAt ok3
example : Machine.SatisfiesAt faultTS faultJS bad m 4 := b.satisfiesAt ok4
example : CorrectAt faultTS faultJS bad 3 := pair.correctAt ok3
example : TypeCorrectAt faultTS bad 4 := pair.parsed.correctAt ok4
example (n : Int) : Exports m [] (letters "broad") [.big n] (.ok (.big 1)) :=
  b.bridge.exports.mpr ⟨_, rfl, by rfl'⟩

private def baseTS := "export function id<T>(x: T): T { return x; }"
private def baseJS := "export function id(x) { return x; }"
private def applyTS (ret : String) := letters (baseTS ++
  "export function f<U>(a: U): U { " ++ ret ++ " }")
private def applyJS (ret : String) := letters (baseJS ++
  "export function f(a) { " ++ ret ++ " }")

example : Machine.verify (applyTS "return id(a) as U;") (applyJS "return id(a);") = true := by rfl'
example : readTS (letters baseTS) = none := by rfl'
example : readTS (applyTS "return missing(a);") = none := by rfl'
example : readTS (applyTS "return f(a);") = none := by rfl'
example : readTS (applyTS "return id(x);") = none := by rfl'
example : readTS (applyTS "return id(a++);") = none := by rfl'
example : readTS (applyTS "return id(a,a);") = none := by rfl'
example : readTS (applyTS "return id<U>(a);") = none := by rfl'
example : readTS (applyTS "return\nid(a);") = none := by rfl'
example : readJS (applyJS "return\rid(a);") = none := by rfl'
example : readJS (applyJS "return\r\nid(a);") = none := by rfl'
example : readJS (applyJS "return id(a) as U;") = none := by rfl'
example : readJS (applyJS "return id(a); log(a);") = none := by rfl'
example : readJS (applyJS "return f(a);") = none := by rfl'
example : readTS (letters (baseTS ++ "export function f<U>(id: U): U { return id(id); }")) =
    none := by rfl'
example : readTS (letters (baseTS ++ "export function id<U>(a: U): U { return id(a); }")) =
    none := by rfl'
example : readTS (letters ("export function a<T>(x:T):T{return b(x);}" ++
    "export function b<U>(y:U):U{return a(y);}")) = none := by rfl'
example : readJS (letters ("export function a(x){return b(x);}" ++
    "export function b(y){return a(y);}")) = none := by rfl'
example : readTS (letters ("export function a<T extends bigint>(x:T):T{return x;}" ++
    "export function b<U extends string>(y:U):U{return a(y) as unknown as U;}")) = none := by rfl'

-- Even an extensionally equal replacement of a call target would change
-- this program. Matching only the expanded return expressions would miss it.
private def sameTS := letters (baseTS ++ "export function copy<T>(x:T):T{return x;}" ++
  "export function f<U>(a:U):U{return id(a);}")
private def changed := letters (baseJS ++ "export function copy(x){return x;}" ++
  "export function f(a){return copy(a);}")
example : typeCheck sameTS = true := by rfl'
example : (readJS changed).isSome = true := by rfl'
example : readPair sameTS changed = none := by rfl'
example : readPair (applyTS "return id(a);") (applyJS "return id(a);" ++ letters baseJS) =
    none := by rfl'

end ECMA.GenericCalls.Tests
