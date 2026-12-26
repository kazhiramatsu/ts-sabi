import DestructureRead

namespace ECMA.Destructure.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

-- Snapshots of objects/destructuring.ts and its emitted ESNext module.
private def source := letters "export function unpack(x: bigint): bigint {
    const [first, , fallback = first + 2n, ...tail] = [x, 0n, undefined, 3n, 4n];
    const { pair: { left }, pivot, ...rest } = {
        pair: { left: first },
        pivot: fallback,
        right: tail[0]
    };
    const [u, , v] = [pivot, ...tail];
    const { right, key: original } = { ...rest, key: left };
    return original * right + u - v;
}

function unpack_ensures(x: bigint, result: bigint): boolean {
    return result === x * 3n + (x + 2n) - 4n;
}
"
private def emitted := letters "export function unpack(x) {
    const [first, , fallback = first + 2n, ...tail] = [x, 0n, undefined, 3n, 4n];
    const { pair: { left }, pivot, ...rest } = {
        pair: { left: first },
        pivot: fallback,
        right: tail[0]
    };
    const [u, , v] = [pivot, ...tail];
    const { right, key: original } = { ...rest, key: left };
    return original * right + u - v;
}
function unpack_ensures(x, result) {
    return result === x * 3n + (x + 2n) - 4n;
}
"

private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private def unpack := (readPair source emitted).get accepted

example : Corresponds source emitted unpack :=
  readPair_iff.mp (Option.some_get accepted).symm
example : unpack.name = letters "unpack" := by rfl'
set_option linter.unusedSimpArgs false in
private theorem positive : ProgramCorrect source emitted := by
  apply ECMA.Destructure.verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args, ECMA.Destructure.terms,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.Effect.put] <;> grind

example (x : Int) : check source emitted x = some true := program_iff.mp positive x
example : runFile (readJS emitted) (letters "unpack") (-11) = some (-46) := by rfl'
example : runFile (readJS emitted) (letters "unpack_ensures") 0 = none := by rfl'

-- A valid pair of texts with an incorrect postcondition.
private def faultSource := letters "export function twice(x: bigint): bigint {
    const [y, z] = [x, 2n];
    return y * z;
}

function twice_ensures(x: bigint, result: bigint): boolean {
    return result === x * 3n;
}
"
private def faultEmitted := letters "export function twice(x) {
    const [y, z] = [x, 2n];
    return y * z;
}
function twice_ensures(x, result) {
    return result === x * 3n;
}
"
example : check faultSource faultEmitted 0 = some true := by rfl'
example : ¬ ProgramCorrect faultSource faultEmitted := by
  apply failed_at 1
  rfl'

-- The minimal two-element example from the syntax harness.
private def minimal := letters "export function use(x: bigint): bigint {
    const [y, z] = [x, 2n];
    return y * z;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x * 2n; }
"
private def minimalJS := letters "export function use(x) {
    const [y, z] = [x, 2n];
    return y * z;
}
function use_ensures(x, result) { return result === x * 2n; }
"
set_option linter.unusedSimpArgs false in
example : ProgramCorrect minimal minimalJS := by
  apply ECMA.Destructure.verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args, ECMA.Destructure.terms,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.Effect.put] <;> grind

private def ts (body : String) (post := "r === x") := letters
  ("export function f(x: bigint): bigint {" ++ body ++
    "} function f_ensures(x: bigint, r: bigint): boolean { return " ++ post ++ "; }")

private def js (body : String) (post := "r === x") := letters
  ("export function f(x) {" ++ body ++
    "} function f_ensures(x, r) { return " ++ post ++ "; }")

-- The iterator remains exhausted after the elision. Both levels of
-- defaulting run, and the second one reads a prior binding.
private def exhausted :=
  "const [a, , { inner: [b = a + 1n] } = { inner: [] }, ...xs] = [x];
   const [c = b] = xs;
   return c - 1n;"
set_option linter.unusedSimpArgs false in
example : ProgramCorrect (ts exhausted) (js exhausted) := by
  apply ECMA.Destructure.verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args, ECMA.Destructure.terms,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.Effect.put] <;> grind

-- A present zero suppresses its default. An overwritten key must not
-- reappear in the object rest, including after another object spread.
private def override :=
  "const base = { k: x, other: 0n };
   const { k, ...rest } = { ...base, k: -x };
   const { k: gone = 1n, other = x } = { ...rest };
   return other + gone - k;"
example : runFile (readJS (js override)) (letters "f") 8 = some 9 := by rfl'
example : runFile (readJS (js override)) (letters "f") (-3) = some (-2) := by rfl'
example : runFile (readJS (js "const a = { x }; const b = [a]; return b[0].x;"))
    (letters "f") 21474836481 = some 21474836481 := by rfl'
example : runFile (readJS (js "const [a] = [x,]; const [b = x] = []; return a - -b;"))
    (letters "f") (-7) = some (-14) := by rfl'

-- The pair comparison retains the bindings, defaults and contract,
-- even when the two versions happen to return the same value.
example : readPair (ts "const [a = 1n] = [x]; return a;")
    (js "const [a = 2n] = [x]; return a;") = none := by rfl'
example : readPair (ts "return x;") (js "return x;" "true") = none := by rfl'
example : readPair (ts "return x;") (js "return x;" ++ letters "function hidden() {}") =
    none := by rfl'
example : readTS minimalJS = none := by rfl'
example : readJS minimal = none := by rfl'
example : readJS (letters "export function f(x) { const [a] = [x]; return a; }") = none := by rfl'

-- Rejected declarations, reads before initialization and out-of-scope
-- identifiers, including names in otherwise inactive default expressions.
example : readJS (js "const [a, a] = [x, x]; return a;") = none := by rfl'
example : readJS (js "const {a: x} = {a: x}; return x;") = none := by rfl'
example : readJS (js "const [a = b, b] = [x, 1n]; return a;") = none := by rfl'
example : readJS (js "const [a = a] = [x]; return a;") = none := by rfl'
example : readJS (js "const [a = global] = [x]; return a;") = none := by rfl'
example : readJS (js "const [a] = [a]; return a;") = none := by rfl'
example : readJS (js "const [a] = [x]; return a;" "r === a") = none := by rfl'
example : readJS (js "const [undefined] = [x]; return x;") = none := by rfl'

-- Built-in objects, dynamic lookup, mutation and non-data properties.
example : readJS (js "const {__proto__: a} = {__proto__: x}; return x;") = none := by rfl'
example : readJS (js "const {toString: a = x} = {}; return a;") = none := by rfl'
example : readJS (js "const a = {get k() {return x;}}; return a.k;") = none := by rfl'
example : readJS (js "const a = [x]; return a[x];") = none := by rfl'
example : readJS (js "const a = [x]; a[0] = x; return a[0];") = none := by rfl'
example : readJS (js "const a = [x]; return a[-1];") = none := by rfl'

-- Invalid or unsupported collection shapes cannot produce a certificate.
example : readJS (js "const [a] = x; return a;") = none := by rfl'
example : readJS (js "const [a] = [...x]; return a;") = none := by rfl'
example : readJS (js "const [{ a }] = []; return a;") = none := by rfl'
example : readJS (js "const { a } = {}; return a;") = none := by rfl'
example : readJS (js "const [a] = [, x]; return a;") = none := by rfl'
example : readJS (js "const a = {x + 1n}; return a.x;") = none := by rfl'
example : readJS (js "const [...a, b] = [x]; return b;") = none := by rfl'
example : readJS (js "const [...a,] = [x]; return a[0];") = none := by rfl'
example : readJS (js "const {...a,} = {x}; return a.x;") = none := by rfl'
example : readJS (js "const [. ..a] = [x]; return a[0];") = none := by rfl'
example : readJS (js "const a = [x]; const b = [.. .a]; return b[0];") = none := by rfl'
example : readJS (js "const a = [x]; return a[00];") = none := by rfl'
example : readJS (js "const [a] = [01n]; return a;") = none := by rfl'
example : readJS (js "const [a] = [1]; return a;") = none := by rfl'
example : readJS (js "return x--1n;") = none := by rfl'
example : readJS (js "return x;" "r < = x") = none := by rfl'
example : readJS (js "return\nx;") = none := by rfl'
example : readJS (js "return\rx;") = none := by rfl'
example : readJS (js "return\r\nx;") = none := by rfl'

end ECMA.Destructure.ReadTests
