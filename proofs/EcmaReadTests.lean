import EcmaRead

namespace EcmaReadTests
open ECMA Source

private def x := letters "x"

-- No TypeScript source or type signatures are supplied to the reader.
example : ((ECMA.read (letters "export const f = x => x < 0n ? -x : x;")).getD []).map Proc.body =
    [.cond (.bin .lt (.var x) (.lit (.big 0))) (.una .neg (.var x)) (.var x)] := by rfl

private def accepted (js : String) := (ECMA.read (letters js)).isSome

example : [
    "function f(x){const y = x + 1n; if (y === 0n) return 1n; return y;}",
    "export const f = (x) => {if (x) {const y = !x; return y;} else return x;};",
    "function f(x){return typeof x === 'bigint' && x > 0n;}",
    "function f(x){return x ?? (null || (NaN + Infinity));}",
    "function f(){return undefined;} export {};",
    "function f(x){return g(g(x));} const g = y => y;"
  ].all accepted := by decide +kernel

-- The annotation hidden in the declaration cannot become a return.
-- A variable in an unreachable arm and a forward read in a const
-- initializer must still be in scope.
example : [
    "function f(x){const y: boolean = x; return y;}",
    "function f(x){return x; return x;}",
    "function f(x){return\nx;}",
    "function f(x){return false ? missing : x;}",
    "function f(x){const y = z; const z = x; return y;}",
    "function f(x){return typeof missing === 'bigint';}",
    "function f(x){const x = 1n; return x;}",
    "function f(x,x){return x;}",
    "function f(){return true;} function f(){return false;}",
    "function f(x){return x(1n);}",
    "function f(){return 1n;} function g(f){return f();}",
    "function f(){return 1n;} function g(){ const a = f(); const f = 0n; return a; }",
    "function f(x){return x;} function g(){return f();}",
    "function f(){return 1n;} function g(){return f(0n);}",
    "function f(x){return x;} function g(){return f(unknown());}",
    "function f(x){return x.length();}",
    "function f(x){return x + 1n;} f(0n);"
  ].all (fun js => !accepted js) := by decide +kernel

-- Standard calls retain every operand, even when the callee ignores
-- extra arguments. Length is a property read with one receiver.
example : ((ECMA.read (letters "function f(x){return x.length;}")).getD []).map Proc.body =
    [.prim .length [.var x]] := by rfl

set_option maxRecDepth 2048 in
example : ((ECMA.read (letters
    "function f(x){return Boolean((Math.max)(x.length, Number()), 1n / 0n);}")).getD []).map
    Proc.body = [.prim .boolean [.prim .max [.prim .length [.var x], .prim .number []],
      .bin .div (.lit (.big 1)) (.lit (.big 0))]] := by rfl

private def operation (js : String) : Option Intrinsic := do
  let [d] ← ECMA.read (letters ("function f(x){return " ++ js ++ ";}")) | none
  let .prim op _ := d.body | none
  some op

example : [
    ("Object.is(x, NaN)", Intrinsic.objectIs), ("Boolean(x)", .boolean),
    ("Number.isNaN(x)", .isNaN), ("Number.isFinite(x)", .isFinite),
    ("Number.isInteger(x)", .isInteger), ("Number.isSafeInteger(x)", .isSafeInteger),
    ("Math.abs(x)", .abs), ("Math.floor(x)", .floor), ("Math.ceil(x)", .ceil),
    ("Math.trunc(x)", .trunc), ("Math.round(x)", .round), ("Math.sign(x)", .sign),
    ("Math.min()", .min), ("Math.max(x, x)", .max), ("Number(x)", .number),
    ("BigInt(x)", .bigInt), ("x.length", .length)
  ].all (fun (js, op) => operation js == some op) := by decide +kernel

-- Method resolution is restricted to direct references to the exact
-- global name. Ordinary calls underneath a native call must still link.
example : [
    "function f(x){return BigInt(missing(x));}",
    "function f(x){return Boolean(x, missing());}",
    "function f(x){return Math.max(f());}",
    "function f(x){return missing().length;}",
    "function f(x){return x.abs(x);}",
    "function f(x){return Math['abs'](x);}",
    "function f(x){return Math.abs.call(null, x);}",
    "function f(x){return Math.sqrt(x);}",
    "function f(x){return Object.abs(x);}",
    "function f(x){return isNaN(x);}",
    "function f(x){return x.size;}",
    "function f(x){return x['length'];}",
    "function f(x){return Math.abs;}",
    "function f(x){const abs = Math.abs; return abs(x);}",
    "function f(x){return new Number(x);}"
  ].all (fun js => !accepted js) := by decide +kernel

-- Catch shadowing at every binding site, including later declarations
-- in the same block, as well as imports that are otherwise unused.
example : [
    "function f(Math){return Math.min();}",
    "function f(x){const Number = x; return Number(x);}",
    "function f(x){const n = BigInt(x); const BigInt = 0n; return n;}",
    "function f(x){return Object.is(x,x);} function Object(x){return x;}",
    "const Boolean = x => x; function f(x){return Boolean(x);}"
  ].all (fun js => !accepted js) := by decide +kernel

example : ["Math", "Object", "Number", "BigInt", "Boolean"].all (fun name =>
    (ECMA.Reader.file (letters "m") [(letters name, letters "lib")]
      (letters "function f(x){return x;}")).isNone) := by decide +kernel

private def unit (name pre body : String) : Project.Module :=
  ⟨letters name, letters (pre ++ body), (letters pre).length⟩

private def lib := unit "lib" "" (
  "export const plus = (x) => x + 1n;\n" ++
  "function hidden(x) {return plus(x);}")
private def deps := "import {plus} from './lib.js';"
private def entry := unit "app" deps "export function twice(x){return plus(plus(x));}"

example : ((readProject [lib, entry]).getD []).map Proc.name =
    ["plus", "hidden", "twice"].map letters := by decide +kernel

example : (readProject [lib, unit "app" deps
    "export function f(x){return Boolean(plus(x));}"]).isSome := by decide +kernel

-- Wrong split, duplicate, cycle, unused private import, or use of a
-- private global would all invalidate the same program.
example : [
    [lib, { entry with offset := entry.offset - 1 }],
    [lib, lib, entry],
    [entry, lib],
    [entry],
    [lib, unit "app" "" "export function f(x){return x;}"],
    [lib, unit "app" "import {hidden} from './lib.js';" "export function f(x){return x;}"],
    [lib, unit "app" deps "export function f(x){return hidden(x);}"],
    [lib, unit "app" deps "export const plus = (x) => x;"],
    [unit "lib" "import {twice} from './app.js';" "export const plus = (x) => x;", entry],
    [unit "lib" "" "export const plus = (x) => x;", entry,
     unit "top" "import {twice} from './app.js';" "export const f = (x) => plus(x);"]
  ].all (fun ms => !(readProject ms).isSome) := by decide +kernel

example : accepted "function f(x){let a=x; a+=2n; const y=a; a*=3n; return y+a;}" =
    true := by decide +kernel
example : accepted "function f(x){const a=x; a+=1n; return a;}" = false := by decide +kernel
example : accepted "function f(x){let a=x; x+=1n; return a;}" = false := by decide +kernel
example : accepted "function f(x){a=1n; let a=x; return a;}" = false := by decide +kernel
example : accepted "function f(x){let a=x; if(x){const a=1n; a=0n; return a;}return a;}" =
    false := by decide +kernel

end EcmaReadTests
