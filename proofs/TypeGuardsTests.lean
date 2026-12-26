import TypeGuardsRead

namespace ECMA.TypeGuards.Tests
open Source (letters)
open ECMA.Assertions (Input)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private def good := letters r#"export function isText(x: unknown): x is string {
    return typeof x === "string";
}

export function isObject(x: unknown): x is object {
    return (typeof x === "object" && x !== null) || typeof x === "function";
}

export function isPresent(x: unknown): x is {} {
    return x != null;
}

export function isAbsent(x: unknown): x is null | undefined {
    return x === null || x === undefined;
}

export function isScalar(x: unknown): x is string | number | bigint | boolean | symbol {
    if (x == null) return false;
    return typeof x !== "object" && typeof x !== "function";
}

export function isZero(x: unknown): x is 0 | 0n {
    return x === -0 || x === 0n;
}

export function isEmpty(x: string | null): x is "" {
    if (x) return false;
    return x !== null;
}

export function isTrue(x: boolean | undefined): x is true {
    return !!x;
}

export function isNumber(x: unknown): x is number {
    if (Number.isNaN(x)) return true;
    return typeof x === "number" && x === x;
}

export function isEitherZero(x: unknown): x is 0 {
    return Object.is(x, -0) || Object.is(x, 0);
}

export function neverCalled(x: never): x is never {
    return false;
}
"#

private def bad := letters r#"export function includesNull(x: unknown): x is object {
    return typeof x === "object" || typeof x === "function";
}

export function missesFunctions(x: unknown): x is object {
    return typeof x === "object" && x !== null;
}

export function missesEmpty(x: string | undefined): x is string {
    return !!x;
}

export function missesNaN(x: unknown): x is number {
    return typeof x === "number" && x === x;
}

export function missesNegativeZero(x: unknown): x is 0 {
    return Object.is(x, 0);
}

export function missesInfinity(x: unknown): x is number {
    return Number.isFinite(x) || Number.isNaN(x);
}

export function includesZero(x: unknown): x is false {
    return x === false || x === 0;
}

export function present(x: unknown): x is {} {
    return x != null;
}
"#

private theorem pass : (readTS good).map (fun f => (f.verify,f.functions.map Function.hasInput)) =
    some (true,[true,true,true,true,true,true,true,true,true,true,false]) := by decide +kernel

example : TypeCorrect good := by
  obtain ⟨f,src,flags⟩ := Option.map_eq_some_iff.mp pass
  exact (readTS_iff.mp src).allProved (congrArg Prod.fst flags)

private def nullPositive : Witness := ⟨.basic .null,true,false⟩
private def fnNegative : Witness := ⟨.basic .fn,false,true⟩
private def textNegative : Witness := ⟨.basic .emptyText,false,true⟩
private def nanNegative : Witness := ⟨.nan,false,true⟩
private def signedNegative : Witness := ⟨.negZero,false,true⟩
private def infiniteNegative : Witness := ⟨.infinity,false,true⟩
private def zeroPositive : Witness := ⟨.basic .zeroNumber,true,false⟩

private theorem verdicts : (readTS bad).map File.verdicts = some
    [some nullPositive,some fnNegative,some textNegative,some nanNegative,
      some signedNegative,some infiniteNegative,some zeroPositive,none] := by decide +kernel

example : ∃ f, Parsed bad f ∧ TypeCounterexampleAt bad f 0 nullPositive ∧
    TypeCounterexampleAt bad f 1 fnNegative ∧ TypeCounterexampleAt bad f 2 textNegative ∧
    TypeCounterexampleAt bad f 3 nanNegative ∧ TypeCounterexampleAt bad f 4 signedNegative ∧
    TypeCounterexampleAt bad f 5 infiniteNegative ∧ TypeCounterexampleAt bad f 6 zeroPositive ∧
    ¬ TypeCorrectAt bad f 4 ∧ TypeCorrectAt bad f 7 ∧ ¬ TypeCorrect bad := by
  obtain ⟨f,found,observed⟩ := Option.map_eq_some_iff.mp verdicts
  have h := readTS_iff.mp found
  refine ⟨f,h,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,
    h.exposesAt ?_,h.exposesAt ?_,h.exposesAt ?_,h.refutedAt (w := signedNegative) ?_,
    h.correctAt ?_,h.refutedProgram (w := nullPositive) (i := 0) ?_⟩ <;> rw [observed] <;> rfl

-- The result is a Boolean even if a short-circuit subexpression is not.
example : (Expr.both .input (.primitive (.lit true))).eval (.prim (.num .negZero)) =
    .prim (.num .negZero) := rfl
example : (Expr.either .input (.primitive (.lit false))).eval (.obj 16) = .obj 16 := rfl
example : classify (.prim (.num (.ord (-(Int.ofNat Rounding.infinity))))) = .infinity := rfl
example : Probe.self.test (.prim (.num .nan)) = false := rfl
example : Probe.positiveZero.test (.prim (.num .negZero)) = false := rfl
example : (Literal.zeroNumber.isEqual (.prim (.num .negZero))) = true := rfl
example : Ty.present.holds (.prim (.str [])) = true := rfl
example : (Ty.base .object).holds (.fn 77) = true := rfl
example : (Ty.base .object).holds (.prim .null) = false := rfl

private def edges := letters r#"export function zero(n: number): n is -0 { return Object.is(0, n) || Object.is(-0, n) }
export function flag(x: unknown): x is false { return false === x; }
export function missing(x: unknown): x is null | undefined { return undefined == x; }
export function isPrimitive(x: unknown): x is string | number | bigint | symbol | boolean | null | undefined {
  if (typeof x === "function") return false;
  if ("object" === typeof x) { return x === null }
  else { return true }
}
export function narrowed(x: unknown): x is (string & {}) | true {
  return typeof x === "string" || true === x;
}
export function negative(x: unknown): x is never {
  return !(!x || x);
}
export function yes(x: true | null): x is true { return !!(x && true); }
export function positive(x: object): x is {} & object { return !!x; }
export function nan(x: unknown): x is number {
  if (Number.isFinite(x)) return true;
  return x !== x || typeof x === "number";
}
export function guard(x: (string | null) & (string | undefined)): x is string { return true; }
export function empty(x: never): x is never { return true; }
"#

example : TypeCorrect edges := type_iff.mp (by decide +kernel)

private def rejected (text : String) := (readTS (letters text)).isNone

example : rejected r#""# = true := by decide +kernel
example : rejected r#"function privateGuard(x: unknown): x is string { return true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): boolean { return true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): asserts x is string { return; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown, y: unknown): x is number { return true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): y is number { return true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: string): x is number { return false; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is any { return true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is { id: 1 } { return true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is Function { return typeof x === "function"; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is 1 { return x === 1; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is number { return x && typeof x === "number"; }"# = true := by decide +kernel
example : rejected r#"export function f(x: boolean): x is true { return x; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is true { return x || false; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is true { return x == true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is 0 { return x == 0; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is true { return !x === true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is object { return !x === null; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is object { return x instanceof Object; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is number { return isFinite(x as number); }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is string { return x === ""; } const y = 0;"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is number { return true; throw x; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is number { return
true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x
is number { return true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is unknown { return true; }
export function f(y: unknown): y is string { return true; }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is unknown { return true; }
export function g(y: unknown): y is unknown { return f(y); }"# = true := by decide +kernel
example : rejected r#"export function f(undefined: unknown): undefined is null { return undefined === null; }"# = true := by decide +kernel
example : rejected r#"export function f(Number: unknown): Number is number { return Number.isNaN(Number); }"# = true := by decide +kernel
example : rejected r#"export function Object(x: unknown): x is 0 { return Object.is(x, -0); }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is 0 { return Object.is(x, x); }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is number { return Number.isFinite(x, 0); }"# = true := by decide +kernel
example : rejected r#"export function f(x: unknown): x is {} { if (x) return true; }"# = true := by decide +kernel

end ECMA.TypeGuards.Tests
