import AssertionsRead

namespace ECMA.Assertions.ReadTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def tsObject := letters r#"export function assertObject(value: unknown): asserts value is object {
    if (value === null) {
        throw new TypeError("null object");
    }
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
"#
private def jsObject := letters r#"export function assertObject(value) {
    if (value === null) {
        throw new TypeError("null object");
    }
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
"#

private def tsTruthy := letters r#"export function assertPresent(x: unknown): asserts x {
    if (!x) {
        throw x;
    }
}
"#
private def jsTruthy := letters r#"export function assertPresent(x) {
    if (!x) {
        throw x;
    }
}
"#

private def tsGuard := letters r#"function isText(value: unknown): value is string {
    return typeof value === "string";
}

export function assertText(x: unknown): asserts x is string {
    if (!isText(x)) {
        throw new TypeError("expected text");
    }
    if (!x) {
        throw new RangeError("empty text");
    }
}
"#
private def jsGuard := letters r#"function isText(value) {
    return typeof value === "string";
}
export function assertText(x) {
    if (!isText(x)) {
        throw new TypeError("expected text");
    }
    if (!x) {
        throw new RangeError("empty text");
    }
}
"#

private def tsFault := letters r#"export function assertObject(value: unknown): asserts value is object {
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
"#
private def jsFault := letters r#"export function assertObject(value) {
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
"#

private def tsGuardFault := letters r#"function isAmount(x: bigint | number | null): x is bigint | number {
    return typeof x === "bigint";
}

export function assertAmount(x: bigint | number | null): asserts x is bigint | number {
    if (!isAmount(x)) {
        throw new TypeError("expected amount");
    }
}
"#
private def jsGuardFault := letters r#"function isAmount(x) {
    return typeof x === "bigint";
}
export function assertAmount(x) {
    if (!isAmount(x)) {
        throw new TypeError("expected amount");
    }
}
"#

private def tsBothFault := letters r#"function isText(x: string | number | null): x is string {
    return x !== null;
}

export function assertText(x: string | number | null): asserts x is string {
    if (!isText(x)) {
        throw "not text";
    }
}
"#
private def jsBothFault := letters r#"function isText(x) {
    return x !== null;
}
export function assertText(x) {
    if (!isText(x)) {
        throw "not text";
    }
}
"#

example : ProgramCorrect tsObject jsObject := program_iff.mp (by rfl')
example : ProgramCorrect tsTruthy jsTruthy := program_iff.mp (by rfl')

private theorem accepted : (readPair tsGuard jsGuard).isSome = true := by rfl'
private def verified := (readPair tsGuard jsGuard).get accepted
private theorem matchesGuard : Corresponds tsGuard jsGuard verified :=
  readPair_iff.mp (Option.some_get accepted).symm

example : verified.names = [letters "isText", letters "assertText"] := by rfl'
example : ProgramCorrect tsGuard jsGuard := matchesGuard.allProved (by rfl')
example : CorrectAt tsGuard jsGuard verified 0 := matchesGuard.correctAt (by rfl')
example : CorrectAt tsGuard jsGuard verified 1 := matchesGuard.correctAt (by rfl')

-- Throwing on the empty string is allowed: normal return still entails
-- membership. The first failed check determines the error category.
example : verified.script.execute .assertion (.prim (.str [])) =
    .error .rangeError (letters "empty text" |>.map Nat.toUInt16) := by rfl'
example : verified.script.execute .assertion (.prim .null) =
    .error .typeError (letters "expected text" |>.map Nat.toUInt16) := by rfl'
example (v : Input) : (readJS jsGuard).bind (fun script => script.invoke (letters "isText") v) =
    none := (matchesGuard.hidden (name := letters "isText") (by rfl') v).2

private def bad := (readPair tsFault jsFault).get (by rfl')
private theorem failure : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')
private theorem nullHit : bad.counterexample = some ⟨false, .null, true, false⟩ := by rfl'
example : Counterexample tsFault jsFault bad ⟨false, .null, true, false⟩ :=
  failure.exposes nullHit
example : ¬ProgramCorrect tsFault jsFault := failure.refuted nullHit

-- A false negative violates the private predicate, even though the
-- assertion throws on that input and remains valid.
private def partialFile := (readPair tsGuardFault jsGuardFault).get (by rfl')
private theorem partialPair : Corresponds tsGuardFault jsGuardFault partialFile :=
  readPair_iff.mp (by rfl')
private theorem negative :
    partialFile.verdicts[0]? = some (some ⟨true, .zeroNumber, false, true⟩) := by rfl'
example : ¬ CorrectAt tsGuardFault jsGuardFault partialFile 0 := partialPair.refutedAt negative
example : CorrectAt tsGuardFault jsGuardFault partialFile 1 := partialPair.correctAt (by rfl')
example : ¬ ProgramCorrect tsGuardFault jsGuardFault := partialPair.refutedProgram negative

private def both := (readPair tsBothFault jsBothFault).get (by rfl')
private theorem bothPair : Corresponds tsBothFault jsBothFault both := readPair_iff.mp (by rfl')
example : CounterexampleAt tsBothFault jsBothFault both 0 ⟨true, .zeroNumber, true, false⟩ :=
  bothPair.exposesAt (by rfl')
example : CounterexampleAt tsBothFault jsBothFault both 1 ⟨false, .zeroNumber, true, false⟩ :=
  bothPair.exposesAt (by rfl')

private def typed (input result body : String) := letters
  ("export function f(x:" ++ input ++ "):" ++ result ++ "{" ++ body ++ "}")
private def js (body : String) := letters ("export function f(x){" ++ body ++ "}")

private def present := "if(x==null){throw x;}"
private def number := "if(typeof x==='number')return;throw new TypeError();"
private def truth := "if(x){return;}else{throw x;}"
private def allThrow := "throw new Error('always');"

example : ProgramCorrect (typed "unknown" "asserts x is number" number) (js number) :=
  program_iff.mp (by rfl')
example : ProgramCorrect (typed "unknown" "asserts x" truth) (js truth) :=
  program_iff.mp (by rfl')
example : ProgramCorrect (typed "unknown" "asserts x is never" allThrow) (js allThrow) :=
  program_iff.mp (by rfl')
example : ProgramCorrect (typed "(number|string|null)&(number|null)" "asserts x is number" present)
    (js present) := program_iff.mp (by rfl')

-- Non-null is insufficient for a truthiness assertion: "" is not null.
example : (readPair (typed "unknown" "asserts x" present) (js present)).bind File.counterexample =
    some ⟨false, .emptyText, true, false⟩ := by rfl'

example : [
    typed "unknown" "x is string" present,
    typed "unknown" "asserts y is number" number,
    typed "unknown" "asserts x is" number,
    typed "unknown" "asserts\nx is number" number,
    typed "unknown" "asserts x\ris number" number,
    typed "unknown" "asserts x is any" number,
    typed "number" "asserts x is string" number,
    typed "unknown" "asserts x is object" "return true;",
    typed "unknown" "asserts x" "if(!x){x=true;}",
    typed "unknown" "asserts x" "if(!other(x)){throw x;}",
    typed "unknown" "asserts x" "if(!x){throw new TypeError(x);}",
    typed "unknown" "asserts x" "if(x.value){throw x;}",
    typed "unknown" "asserts x" "throw new CustomError();",
    typed "unknown" "asserts x" "if (x == 0) throw x;",
    typed "unknown" "asserts x" "throw y;",
    typed "any" "asserts x" truth,
    typed "unknown,y:unknown" "asserts x" truth,
    letters "function g(y:number):y is number{return true;}" ++
      typed "unknown" "asserts x is number" "if(!g(x))throw x;",
    letters "function g(y:unknown):x is number{return true;}" ++
      typed "unknown" "asserts x is number" "if(!g(x))throw x;",
    letters "function g(y:unknown):y is number{return\ntrue;}" ++
      typed "unknown" "asserts x is number" "if(!g(x))throw x;"
  ].all (fun t => (readTS t).isNone) = true := by decide +kernel

example : [
    js "throw\nx;", js "throw \r x;", js "throw\r\nx;",
    js "if(!x){throw\nnew Error();}",
    js "if(!x){throw/*hidden*/x;}",
    js "throw new TypeError('x');return;",
    js "if(!x){throw new TypeError('x');other();}",
    js "if(!x){return true;}",
    js "if(!x){throw x}return;",
    js "if(!x){throw x;}sideEffect();",
    js "if(!x === null) throw x;",
    js "if(!x)throw 1;",
    js "if(x instanceof Object) return;",
    js "if(!x){throw new Error('a\nb');}",
    letters "export function f(x:unknown){throw x;}",
    letters "export function f(x):asserts x{throw x;}",
    letters "function g(x){return true;}export function f(g){if(!g(g))throw g;}",
    letters "export function f(TypeError){throw new TypeError();}",
    letters "export function f(x){if(!x){throw x;}}export function g(){}"
  ].all (fun t => (readJS t).isNone) = true := by decide +kernel

example : readPair (typed "unknown" "asserts x" truth)
    (js "if(x){return;}else{throw new TypeError();}") = none := by decide +kernel
example : readPair (typed "unknown" "asserts x" allThrow)
    (js "throw new Error('other');") = none := by decide +kernel
example : readPair (typed "unknown" "asserts x" allThrow)
    (js "throw new TypeError('always');") = none := by decide +kernel
example : readPair tsGuard (letters "function isText(value){return true;}
  export function assertText(x){if(!isText(x)){throw new TypeError('expected text');}
    if(!x){throw new RangeError('empty text');}}") = none := by decide +kernel

end ECMA.Assertions.ReadTests
