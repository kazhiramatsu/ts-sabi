import EffectRead

/- Exercise the source and target decoders directly. In particular, a
   target with missing or additional statements cannot use the source
   annotations or function body to complete its derivation. -/
namespace ECMA.Effect.ReadTests
open Source
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

private def source := letters
  "let a: bigint = 0n; let b = -1n;
   export function update(x: bigint): bigint {
     a += 1n;
     b = 1n / x;
     return b;
   }
   function update_ensures(x: bigint, oldA: bigint, oldB: bigint,
     result: bigint, newA: bigint, newB: bigint): boolean {
     return newA === oldA + 1n && result === newB;
   }
   function update_throws(x: bigint, oldA: bigint, oldB: bigint,
     newA: bigint, newB: bigint): boolean {
     return x === 0n && newA === oldA + 1n && newB === oldB;
   }"

private def emitted := letters
  "let a = 0n; let b = -1n;
   export function update(x) {
     a += 1n;
     b = 1n / x;
     return b;
   }
   function update_ensures(x, oldA, oldB, result, newA, newB) {
     return newA === oldA + 1n && result === newB;
   }
   function update_throws(x, oldA, oldB, newA, newB) {
     return x === 0n && newA === oldA + 1n && newB === oldB;
   }"

private def var (s : String) : Expr := .var (letters s)
private def one : Expr := .lit (.big 1)
private def incremented : Expr := .bin .eq (var "newA") (.bin .add (var "oldA") one)
private def expected : Script :=
  ⟨[(letters "a",0), (letters "b",-1)], [
    ⟨true, letters "update", [letters "x"],
      .write (letters "a") (.bin .add (var "a") one)
       (.write (letters "b") (.bin .div one (var "x")) (.ret (var "b")))⟩,
    ⟨false, letters "update_ensures", ["x","oldA","oldB","result","newA","newB"].map letters,
      .ret (.bin .andOp incremented (.bin .eq (var "result") (var "newB")))⟩,
    ⟨false, letters "update_throws", ["x","oldA","oldB","newA","newB"].map letters,
      .ret (.bin .andOp (.bin .andOp (.bin .eq (var "x") (.lit (.big 0))) incremented)
             (.bin .eq (var "newB") (var "oldB")))⟩]⟩
example : readTS source = some expected := by rfl
example : readJS emitted = some expected := by rfl

private def ts (body : String) :=
  readTS (letters ("let a = 0n; function f(x: bigint): bigint {" ++ body ++ "}"))

private def js (body : String) :=
  readJS (letters ("let a = 0n; function f(x) {" ++ body ++ "} export {};"))

-- The target's final empty export only marks the file as a module.
-- Off-by-one changes to the assignment or its target break this equality.
private def assigned : Script :=
  ⟨[([97], 0)], [⟨false, [102], [[120]],
    .write [97] (.bin .add (.var [97]) (.var [120])) (.ret (.var [97]))⟩]⟩

example : ts "a += x; return a" = some assigned := by rfl
example : js "a += x; return a;" = some assigned := by rfl

example : [
    "a += x; a -= 1n; a *= 2n; a /= 3n; a %= 4n; return a;",
    "const ok = !x || x < 1n; if (ok) return -x; a = x; return x;",
    "if (x !== 0n) { a = x; return a } else { return 0n }",
    "if (x) { const y = x; return y } else { const y = a; return y }",
    "if (x > 0n) return 1n; else if (x < 0n) return -1n; else return 0n;",
    "const y = x === 0n ? - -a : a / x; return /* same line */ y;"
  ].all (fun body => (ts body).isSome && (js body).isSome) := by decide +kernel

example : (ts "const y: bigint = a; const z: boolean = x < y; return z ? y : x;").isSome := by
  decide +kernel

-- Reject a binding even in a dead path. An uninitialized or shadowed
-- identifier must not turn into a read of an outer binding.
example : [
    "return\nx;", "return/*\n*/x;", "return//c\nx;", "return\u2028x;",
    "return a; a = 0n;", "a = 1n;", "if (x) return a;",
    "a = x; return --a;", "return a++;", "return x++ + 1n;",
    "x = a; return x;", "missing = x; return a;",
    "const a = x; return a;", "const x = a; return x;", "const f = x; return f;",
    "if (x) { const y = x; return y } const y = a; return y;",
    "if (x) { if (a) { const y = x; return y } return a } const y = a; return y;",
    "if (x) return x; else const y = a; return y;",
    "const z = z; return z;", "const z = y; const y = 1n; return z;",
    "const y = x; const y = a; return y;", "const y = x; y = a; return y;",
    "if (false) { return missing; } return x;", "return false ? f(a) : x;",
    "return x.value;", "return x[0n];", "return x ?? a;", "return (x == a) ? x : a;",
    "return x! == a ? x : a;", "return a = x;", "return 42;"
  ].all (fun body => (ts body).isNone && (js body).isNone) := by decide +kernel

-- A leading underscore creates an identifier. It cannot be stripped as
-- a digit separator to turn a reference into a literal global initializer.
example : [
    "let _1n = 3n; let a = _1n; function f(){return a;}",
    "let a = 1n; let a = 2n; function f(){return a;}",
    "let a = 1n; function a(){return a;}",
    "let a = 1n; function f(a){return a;}",
    "let a = 1n; function f(\\u0061){return a;}",
    "function f(arguments){return arguments;}", "function f(while){return while;}",
    "function f(x,x){return x;}", "function f(f){return f;}",
    "function f(){return 0n;} function f(){return 1n;}",
    "function f(g){return g;} function g(){return 0n;}",
    "let a = 0n; function f(){return a;} a = 1n;",
    "let a = 0n; function f(){return a;} export {}; f();",
    "let a: bigint = 0n; function f(){return a;}",
    "function f(x: bigint){return x;}", "function f(x): bigint {return x;}",
    "function f(x){const y: bigint = x; return y;}", "export {};"
  ].all (fun code => (readJS (letters code)).isNone) := by decide +kernel

example : [
    "function f(x): bigint {return x;}", "function f(x: bigint){return x;}",
    "function f(x: boolean): bigint {return 0n;}",
    "function f(x: bigint): boolean {return true;}",
    "function f_ensures(x: bigint): bigint {return x;}",
    "function f_throws(x: bigint): bigint {return x;}"
  ].all (fun code => (readTS (letters code)).isNone) := by decide +kernel

-- Read-only specifications may use local constants, but never the cells.
private def spec (suffix body : String) :=
  readTS (letters ("let a = 0n; function f_" ++ suffix ++ "(x: bigint): boolean {" ++ body ++ "}"))

example : ["ensures", "throws"].all (fun s =>
    (spec s "const ok = x !== 0n; return ok;").isSome &&
    ["a = x; return true;", "return a === x;", "return true || a === x;",
     "if (false) { a += 1n; return true; } return false;",
     "const y = a; return y > x;"].all (fun b => (spec s b).isNone)) := by decide +kernel

end ECMA.Effect.ReadTests
