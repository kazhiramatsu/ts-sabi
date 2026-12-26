import AssertionsType

namespace ECMA.Assertions.TypeTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def assertObjectTS := letters r#"export function assertObject(value: unknown): asserts value is object {
    if (value === null) {
        throw new TypeError("null object");
    }
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
"#

private def assertTruthyTS := letters r#"export function assertPresent(x: unknown): asserts x {
    if (!x) {
        throw x;
    }
}
"#

private def assertGuardTS := letters r#"function isText(value: unknown): value is string {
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

private def assertFaultTS := letters r#"export function assertObject(value: unknown): asserts value is object {
    if (typeof value !== "object" && typeof value !== "function") {
        throw new TypeError("expected object");
    }
}
"#

private def assertGuardFaultTS := letters r#"function isAmount(x: bigint | number | null): x is bigint | number {
    return typeof x === "bigint";
}

export function assertAmount(x: bigint | number | null): asserts x is bigint | number {
    if (!isAmount(x)) {
        throw new TypeError("expected amount");
    }
}
"#

private def assertBothFaultTS := letters r#"function isText(x: string | number | null): x is string {
    return x !== null;
}

export function assertText(x: string | number | null): asserts x is string {
    if (!isText(x)) {
        throw "not text";
    }
}
"#

private def assertNeverInputTS := letters r#"export function assertUnreachable(x: never): asserts x {
    return;
}
"#

private def assertAlwaysThrowsTS := letters r#"function isImpossible(value: unknown): value is never {
    return false;
}

export function assertImpossible(x: unknown): asserts x is never {
    if (!isImpossible(x)) {
        throw new Error("always");
    }
}
"#

private def assertTruthyFaultTS := letters r#"export function assertPresent(x: unknown): asserts x {
    if (x == null) {
        throw x;
    }
}
"#

-- Each declaration's own input domain determines whether its
-- universal judgment has any inputs and any normal returns.
private def report (f : File) :=
  (f.names, f.verdicts, f.functions.map Function.hasInput, f.functions.map Function.hasNormal)

example : TypeCorrect assertObjectTS := type_iff.mp (by rfl')
example : TypeCorrect assertTruthyTS := type_iff.mp (by rfl')
example : TypeCorrect assertGuardTS := type_iff.mp (by rfl')

private def guarded := (readTS assertGuardTS).get (by rfl')
private theorem guardedSource : Parsed assertGuardTS guarded := readTS_iff.mp (by rfl')
example : report guarded =
    ([letters "isText", letters "assertText"], [none, none], [true,true], [true,true]) := by rfl'
example (v : Input) :
    (readTS assertGuardTS).bind (fun src => src.script.invoke (letters "isText") v) = none :=
  guardedSource.hidden (by rfl') v

-- A type-correct assertion may still reject some strings. The guard
-- must accept every string and reject every other value.
example (v : Input) : evaluate v guarded.script.expression = true ↔
    Domain.Accepts v (.primitive (.atom .str)) :=
  (guardedSource.correctAt (i := 0) (by rfl')).helper (by rfl')
    (guardFn := guarded.helper.get (by rfl')) (by rfl') v (by change True; trivial)

example (v : Input) {out : Primitive.Value}
    (h : (readTS assertGuardTS).bind (fun src => src.script.invoke guarded.name v) =
      some (.returned out)) :
    out = .undef ∧ Domain.Accepts v (.primitive (.atom .str)) :=
  (guardedSource.correctAt (i := 1) (by rfl')).returns (by rfl') v (by change True; trivial) h

private def noNullCheck := (readTS assertFaultTS).get (by rfl')
private theorem wrongObject : TypeCounterexampleAt assertFaultTS noNullCheck 0
    ⟨false,.null,true,false⟩ :=
  (readTS_iff.mp (show readTS assertFaultTS = some noNullCheck by rfl')).exposesAt (by rfl')

example : (readTS assertFaultTS).map (fun src => src.script.execute .assertion (.prim .null)) =
    some (.returned .undef) := by
  obtain ⟨role, _, tag, _, returned, _⟩ := wrongObject.replay
  cases role with
  | helper => contradiction
  | assertion => exact returned

private def partialFile := (readTS assertGuardFaultTS).get (by rfl')
private theorem partialSource : Parsed assertGuardFaultTS partialFile := readTS_iff.mp (by rfl')
private theorem missedNumber :
    partialFile.verdicts[0]? = some (some ⟨true,.zeroNumber,false,true⟩) := by rfl'
example : ¬TypeCorrectAt assertGuardFaultTS partialFile 0 := partialSource.refutedAt missedNumber
example : TypeCorrectAt assertGuardFaultTS partialFile 1 := partialSource.correctAt (by rfl')
example : ¬TypeCorrect assertGuardFaultTS := partialSource.refutedProgram missedNumber

private def failed := (readTS assertBothFaultTS).get (by rfl')
private theorem both : Parsed assertBothFaultTS failed := readTS_iff.mp (by rfl')
example : TypeCounterexampleAt assertBothFaultTS failed 0 ⟨true,.zeroNumber,true,false⟩ :=
  both.exposesAt (by rfl')
example : TypeCounterexampleAt assertBothFaultTS failed 1 ⟨false,.zeroNumber,true,false⟩ :=
  both.exposesAt (by rfl')

-- A reachable return in the AST need not have an admissible input.
example : (readTS assertNeverInputTS).map report =
    some ([letters "assertUnreachable"], [none], [false], [false]) := by rfl'
example : TypeCorrect assertNeverInputTS := type_iff.mp (by rfl')

-- Both declarations admit inputs. The guard always returns false, so
-- it has normal returns while the assertion always throws.
private def always := (readTS assertAlwaysThrowsTS).get (by rfl')
private theorem alwaysSource : Parsed assertAlwaysThrowsTS always := readTS_iff.mp (by rfl')
example : report always =
    ([letters "isImpossible", letters "assertImpossible"], [none, none], [true,true], [true,false]) :=
  by rfl'
example : TypeCorrect assertAlwaysThrowsTS := alwaysSource.allProved (by rfl')
example (v : Input) : always.script.execute .helper v = .returned (.bool false) := by rfl'
example (v : Input) : always.script.execute .assertion v =
    .error .error ((letters "always").map Nat.toUInt16) := by rfl'
example : ¬(Function.mk always .assertion).HasNormal := by
  rw [← Function.hasNormal_iff]
  decide +kernel

-- Non-null does not imply truthy. The first witness is the empty string.
private def truthFault := (readTS assertTruthyFaultTS).get (by rfl')
private theorem truthSource : Parsed assertTruthyFaultTS truthFault := readTS_iff.mp (by rfl')
private theorem emptyText :
    truthFault.verdicts[0]? = some (some ⟨false,.emptyText,true,false⟩) := by rfl'
example : TypeCounterexampleAt assertTruthyFaultTS truthFault 0 ⟨false,.emptyText,true,false⟩ :=
  truthSource.exposesAt emptyText
example : ¬TypeCorrect assertTruthyFaultTS := truthSource.refutedProgram emptyText

-- Each private declaration needs a proof even when the main assertion
-- never calls it. The guard misses every string, including "".
example : (readTS (letters r#"function neverText(v: unknown): v is string { return false; }
export function checkTrue(x: boolean): asserts x { if (!x) throw x; }
"#)).map report =
    some ([letters "neverText", letters "checkTrue"],
      [some ⟨true,.emptyText,false,true⟩, none], [true,true], [true,true]) := by rfl'

-- A normal return on a falsy string also refutes a truthiness claim.
example : (readTS (letters r#"export function assertNonNull(x: unknown): asserts x { if (typeof x === "string") return; throw x; }
"#)).bind File.counterexample =
    some ⟨false,.emptyText,true,false⟩ := by rfl'

-- These complete TypeScript modules pass strict type checking. The
-- reader rejects unsupported signatures, bindings and effects, including
-- a helper that requires reasoning about narrowing at an individual call.
example : ([
    "function isText(x: string): x is string { return true; }\nexport function assertText(x: unknown): asserts x is string {\n    if (typeof x === \"string\" && isText(x)) return;\n    throw x;\n}",
    "export function assertUndefined(undefined: unknown): asserts undefined is undefined {\n    if (undefined !== undefined) throw undefined;\n}",
    "export function isText(x: unknown): x is string { return typeof x === \"string\"; }",
    "export function isText(x: unknown): x is string { return true; }\nexport function assertText(x: unknown): asserts x is string { if (!isText(x)) throw x; }",
    "export function assertTruthy(x: unknown): asserts x { x = true; }",
    "function test(x: unknown): x is string { throw x; }\nexport function assertText(x: unknown): asserts x is string { if (!test(x)) throw x; }",
    "export function assertText(x: unknown): asserts x is string;\nexport function assertText(x: unknown): asserts x is string { if (!x) throw x; }",
    "export function assertTruthy(x: unknown): asserts x { if (x == 0) throw x; }",
    "export function assertObject(TypeError: unknown): asserts TypeError is object { throw TypeError; }"
    ].all fun source => (readTS (letters source)).isNone) = true := by decide +kernel

end ECMA.Assertions.TypeTests
