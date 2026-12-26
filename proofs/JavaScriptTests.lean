import JavaScript

/- Check the independent reader, including altered modules that the CLI
   byte comparison would discard before invoking Lean. -/
namespace JavaScriptTests
open Source

private def same (ts js : String) : Bool := Id.run do
  let t := letters ts
  let j := letters js
  let some ds := declarationsOf t | return false
  let some fs := Scalar.library t ds | return false
  return decide (JavaScript.bindings j = JavaScript.expectedBindings t) &&
    decide (JavaScript.library t j ds = some fs) &&
    fs.all (fun slot => slot.1.isSome || slot.2.isSome) &&
    (JavaScript.guardIds ds).all (fun i => decide (JavaScript.guardAtId t j ds i = predicate t ds i))

private def original :=
  "export const sub = (a: bigint, b: bigint): bigint => a - b;" ++
  "function sub_ensures(x: bigint, y: bigint, r: bigint): boolean {return r === x - y;}"

private def sub := "export const sub = (a,b) => a-b;"
private def post := "function sub_ensures(x,y,r) {return r === x-y;}"
private def emitted := sub ++ post

private def text := letters original
private def output := letters emitted
private def ds := (declarationsOf text).getD []
private def fs := (Scalar.library text ds).getD []

example : JavaScript.Agrees text output ds :=
  ⟨by decide +kernel, by decide +kernel,
    ⟨fs, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

example : same original ("/*a*/" ++ sub ++ "\n" ++ post) = true := by decide +kernel
example : same original ("const sub = (a,b) => a-b;" ++ post) = false := by decide +kernel
example : same original ("export const sub = (b,a) => a-b;" ++ post) = false := by decide +kernel
example : same original ("export const sub = (a,b) => b-a;" ++ post) = false := by decide +kernel
example : same original ("export function sub(a,b) {return a-b;}" ++ post) = false := by decide +kernel
example : same original (sub ++ "function sub_ensures(x,y,r){return true;}") = false := by decide +kernel
example : same original (post ++ sub) = false := by decide +kernel
example : same original sub = false := by decide +kernel
example : same original (emitted ++ "function extra() { return 1; }") = false := by decide +kernel
example : same original (sub ++ "run();" ++ post) = false := by decide +kernel
example : same original (emitted ++ "export {}; throw 1;") = false := by decide +kernel

private def typed :=
  "type R = {readonly const: bigint}; export function id(r: R): bigint {" ++
  "const x: bigint = r.const\nreturn x\n}" ++
  "function id_ensures(s:R,v:bigint):boolean {return v === s.const;}"

private def field (value : String) :=
  "export function id(r){const x = " ++ value ++ ";return x;}" ++
  "function id_ensures(s,v){return v === s.const;}"

example : same typed (field "r.const") = true := by decide +kernel
example : same typed (field "0n") = false := by decide +kernel

private def loop :=
  "function size(xs: readonly boolean[]): bigint {let k = 0; let n = 0n;" ++
    "while (k < xs.length) {n += 1n; ++k;} return n;}" ++
    "function size_ensures(xs: readonly boolean[],n: bigint): boolean {return n === BigInt(xs.length);}"

private def update (op : String) :=
  "function size(xs){let k = 0;let n = 0n;while(k < xs.length){n += 1n;" ++
    op ++ "k;}return n;}function size_ensures(xs,n){return n === BigInt(xs.length);} export {};"

example : same loop (update "++") = true := by decide +kernel
example : same loop (update "+ +") = false := by decide +kernel
example : same loop (update "+/*gap*/+") = false := by decide +kernel
example : same loop (update "+\n+") = false := by decide +kernel

private def predicateSource :=
  "export function isBig(v: bigint | null): v is bigint {return v !== null;}"

example : same predicateSource "export function isBig(v){return v !== null;}" = true := by decide +kernel
example : same predicateSource "export function isBig(v){return v === null;}" = false := by decide +kernel

private def localTS := "function keep(x: bigint): bigint { return x; }"
private def localJS := "function keep(x){ return x; }"
private def listed := "export {keep,};"

example : same (listed ++ localTS) (localJS ++ listed) = true := by decide +kernel
example : same (localTS ++ listed) ("export " ++ localJS) = true := by decide +kernel
example : same (localTS ++ listed) localJS = false := by decide +kernel
example : same localTS (localJS ++ listed) = false := by decide +kernel

private def ignoresNeither (clause : String) :=
  (entries (letters (localTS ++ clause))).isNone &&
  (JavaScript.definitions (letters (localJS ++ clause))).isNone

example : ["export {missing};", "export {keep,keep};", "export {keep as renamed};",
    "export {keep} from './other.js';", "export {keep}; run();", listed ++ listed].all
    ignoresNeither = true := by decide +kernel

end JavaScriptTests
