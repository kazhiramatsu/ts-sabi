import GenericFunctionRead

namespace ECMA.GenericFunctions.Tests
open Source
open ECMA.Assertions (Input)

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
export function absent<A extends object>(x: A | undefined): A | null {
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

private theorem readGood : (readPair ts js).isSome = true := by rfl'
private def good := (readPair ts js).get readGood
private theorem matched : Corresponds ts js good :=
  readPair_iff.mp (Option.some_get readGood).symm
private theorem confirmed : ProgramCorrect ts js := matched.allProved (by rfl')

example : TypeCorrect ts := confirmed.typed
example : TypeCorrect ts := matched.parsed.allProved (by rfl')
example : TypeCorrectAt ts good 0 := matched.parsed.correctAt (by rfl')
example : CorrectAt ts js good 1 := matched.correctAt (by rfl')
example : good.names = ["id", "asBig", "absent"].map letters := by rfl'
example (v : Input) : (readJS js).bind (fun code => invoke code (letters "id") v) = some v :=
  by rfl'

-- Even values with the same primitive tag must not be interchanged.
-- The two identity cases below include callable objects and signed zero.
example : (readJS js).bind (fun code => invoke code (letters "id") (.prim (.num .negZero))) =
    some (.prim (.num .negZero)) := by rfl'
example (id : Nat) : (readJS js).bind (fun code => invoke code (letters "absent") (.fn id)) =
    some (.fn id) := by rfl'
example : (readJS js).bind (fun code => invoke code (letters "absent") (.prim .undef)) =
    some (.prim .null) := by rfl'

private def unsafeTS := letters r#"
export function replace<T extends string>(x: T): T {
    if (x) { return "a" as T; }
    return x;
}
export function forget<T>(x: T | undefined): T {
    return x as T;
}
export function safe<T extends bigint>(x: T): T {
    return x as unknown as T;
}"#

private def actualJS := letters r#"
export function replace(x) {
    if (x) { return "a"; }
    return x;
}
export function forget(x) { return x; }
export function safe(x) { return x; }
"#

private theorem readFault : (readPair unsafeTS actualJS).isSome = true := by rfl'
private def bad := (readPair unsafeTS actualJS).get readFault
private theorem pair : Corresponds unsafeTS actualJS bad :=
  readPair_iff.mp (Option.some_get readFault).symm
private def swap : Witness := ⟨.text, true, true, .text [97]⟩
private def missing : Witness := ⟨.undef, false, false, .argument⟩
private theorem first : bad.verdicts[0]? = some (some swap) := by rfl'
private theorem second : bad.verdicts[1]? = some (some missing) := by rfl'

example : bad.verdicts = [some swap, some missing, none] := by rfl'
example : TypeCounterexampleAt unsafeTS bad 0 swap := pair.parsed.exposesAt first
example : CounterexampleAt unsafeTS actualJS bad 0 swap := pair.exposesAt first
example : swap.value = .prim (.str [98]) := rfl
example : swap.inst (.prim (.str [98])) := ⟨rfl, rfl⟩
example : ¬swap.inst (.prim (.str [97])) := by
  rintro ⟨_, eq⟩
  change Input.prim (.str [97]) = .prim (.str [98]) at eq
  simp at eq
example (v : Input) : ¬missing.inst v := fun h => Bool.noConfusion h.1
example : ¬TypeCorrectAt unsafeTS bad 1 := pair.parsed.refutedAt second
example : ¬CorrectAt unsafeTS actualJS bad 1 := pair.refutedAt second
example : ¬TypeCorrect unsafeTS := pair.parsed.refutedProgram first
example : ¬ProgramCorrect unsafeTS actualJS := pair.refutedProgram second
example : CorrectAt unsafeTS actualJS bad 2 := pair.correctAt (by rfl')

-- Source-only use, a separate check without consulting the emitter.
private def onlyTS := letters "export function trust<T extends bigint>(x:T):T{return 7n as any;}"
private theorem admitted : (readTS onlyTS).isSome = true := by rfl'
private def alone := (readTS onlyTS).get admitted
private theorem source : Parsed onlyTS alone := readTS_iff.mp (Option.some_get admitted).symm
private def seven : Witness := ⟨.zeroBig, false, true, .big 7⟩
example : TypeCounterexampleAt onlyTS alone 0 seven := source.exposesAt (by rfl')
example : ¬TypeCorrect onlyTS :=
  source.refutedProgram (i := 0) (w := seven) (by rfl')

-- Unsupported types, hidden effects and broken erasure never verify.
private def unsupportedTS (text : String) := (readTS (letters text)).isNone
private def unsupportedJS (text : String) := (readJS (letters text)).isNone

example : readPair ts actualJS = none := by rfl'
example : readPair unsafeTS js = none := by rfl'
example : readJS ts = none := by rfl'
example : readTS js = none := by rfl'
example : readPair onlyTS (letters "export function trust(x){return x;}") = none := by rfl'

example : [
    "", "export function f<T>(x: T): T { return global; }",
    "export function f<T extends any>(x: T): T { return x; }",
    "export function f<T>(x: Other): T { return x; }",
    "export function f<T>(x: T): Other { return x; }",
    "export function f<T, U>(x: T): U { return x as U; }",
    "export function f<T>(x: T): T { return x as U; }",
    "export function f<T>(x: T): T { return x\nas T; }",
    "export function f<T>(x: T): T { return x.prop as T; }",
    "export function f<T>(x: T): T { return get(x) as T; }",
    "export function f<T>(x: T): T { if (test(x)) return x; return x; }",
    "export function f<T>(x: T): T { x = external; return x; }",
    "export function f<T>(x: T): T { return x; } export function f<U>(y: U): U { return y; }"
  ].all unsupportedTS = true := by rfl'

example : [
    "", "export function f(x){ return x as T; }",
    "export function f(x){ return\nx; }", "export function f(x){ return\r\nx; }",
    "export function f(x){ return x ? ? null; }", "export function f(x){ return x ?? x || true; }",
    "export function f(x){ return x.value; }", "export function f(x){ return x(); }",
    "export function f(x){ return this; }", "export function f(x){ return value; }",
    "export function f(x){ return arguments; }", "export function f(x){ return ++x; }",
    "export function f(x){ throw x; }", "export function f(x){ if (x) return x; }",
    "export function f(x){ return x; } f(0);"
  ].all unsupportedJS = true := by rfl'

end ECMA.GenericFunctions.Tests
