import UMDProgram

namespace ECMA.UMD.Tests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

private def direct := letters
  "export as namespace Cost; export function quote(value: bigint): bigint;"

private def equals := letters
  "export as namespace Cost; export = Price; declare namespace Price { function quote(x: bigint): bigint; }"

private def branch := r#"
    if (typeof module === "object" && module !== null) {
        module.exports = factory();
    } else if (typeof define === "function" && define.amd) {
        define([], factory);
    } else {
        globalThis.Cost = factory();
    }
"#

private def ts (expected : String) := letters (r#"
declare var module: { exports: unknown } | undefined;
declare var define: { (deps: [], factory: () => unknown): void; amd: boolean; } | undefined;
declare var Cost: { quote(x: bigint): bigint; };
(function (factory: () => typeof Cost) {"# ++ branch ++ r#"})(function () {
    function quote(x: bigint): bigint { return factor(x) + 1n; }
    function quote_ensures(x: bigint, r: bigint): boolean { return r === "# ++ expected ++ r#"; }
    function factor(x: bigint): bigint { return 2n * x; }
    function factor_ensures(x: bigint, r: bigint): boolean { return r === x + x; }
    return { quote };
});"#)

private def js (expected : String) := letters (r#"
"use strict";
(function (factory) {"# ++ branch ++ r#"})(function () {
    function quote(x) { return factor(x) + 1n; }
    function quote_ensures(x, r) { return r === "# ++ expected ++ r#"; }
    function factor(x) { return 2n * x; }
    function factor_ensures(x, r) { return r === x + x; }
    return { quote };
});"#)

private def valid := "x + 1n + x"
private def wrong := "x + 1n"
private theorem parsed : (readTriple direct (ts valid) (js valid)).isSome = true := by rfl'
private def good := (readTriple direct (ts valid) (js valid)).get parsed
private theorem matched : Corresponds direct (ts valid) (js valid) good :=
  readTriple_iff.mp (Option.some_get parsed).symm

example : ProgramCorrect direct (ts valid) (js valid) := matched.allProved (by rfl')
example : CorrectAt direct (ts valid) (js valid) good 1 := matched.correctAt (by rfl')
example : good.names = [letters "quote", letters "factor"] := by rfl'
example : good.program.factory.keys = [letters "quote"] := by rfl'
example (args : List Int) (out : Int) : ¬good.program.factory.Call (letters "factor") args out :=
  Factory.call_private (by rw [show good.program.factory.keys = [letters "quote"] by rfl']; decide) args out
example : good.program.factory.get (letters "quote_ensures") = none :=
  matched.shapes.1.private_name (by
    rw [show good.surface.names = [letters "quote"] by rfl']; decide)
example (host : Host) :
    (Reader.emitted (js valid)).bind (fun p => (p.load host).receive good.surface.alias) =
      some ⟨host.next, good.program.factory⟩ := (matched.published host).2

-- The inner namespace's name and parameter labels need not be the global alias
-- and implementation labels. Index one is proved even when index zero fails.
private theorem accepted : (readTriple equals (ts wrong) (js wrong)).isSome = true := by rfl'
private def bad := (readTriple equals (ts wrong) (js wrong)).get accepted
private theorem mismatch : Corresponds equals (ts wrong) (js wrong) bad :=
  readTriple_iff.mp (Option.some_get accepted).symm
private def witness : Witness := ⟨letters "quote", [1], 3, 2⟩
private theorem hit : bad.verdicts[0]? = some (some witness) := by rfl'
example : CounterexampleAt equals (ts wrong) (js wrong) bad 0 witness := mismatch.exposesAt hit
example : ¬CorrectAt equals (ts wrong) (js wrong) bad 0 := mismatch.refutedAt hit
example : ¬ProgramCorrect equals (ts wrong) (js wrong) := mismatch.refutedProgram hit
example : CorrectAt equals (ts wrong) (js wrong) bad 1 := mismatch.correctAt (by rfl')

-- The script supplies its own implementation and postcondition.
example : readTriple direct (ts valid) (js wrong) = none := by rfl'

example : Reader.source (js valid) = none := by rfl'
example : Reader.emitted (ts valid) = none := by rfl'

private def agrees (decl : String) :=
  (Reader.declaration (letters decl)).any fun surface => surface.check good.program

example : agrees "export as namespace Another; export function quote(x: bigint): bigint;" =
    false := by rfl'
example : agrees "export as namespace Cost; export function quote(): bigint;" = false := by rfl'
example : agrees "export as namespace Cost; export function factor(x: bigint): bigint;" =
    false := by rfl'
example : agrees ("export as namespace Cost; export function quote(x: bigint): bigint;" ++
    "export function factor(x: bigint): bigint;") = false := by rfl'

private def invalidDeclaration (text : String) :=
  (Reader.declaration (letters text)).isNone

example : [
    "export function quote(x: bigint): bigint;",
    "export as namespace Cost;",
    "export as namespace Cost; function quote(x: bigint): bigint;",
    "export as namespace Cost; export function quote(x: number): bigint;",
    "export as namespace Cost; export function quote(x?: bigint): bigint;",
    "export as namespace Cost; export function quote(x: bigint): number;",
    "export as namespace Cost; export function quote_ensures(): bigint;",
    "export as namespace Cost; export function q(): bigint; export function q(): bigint;",
    "export as namespace Cost; export = One; declare namespace Two { function q(): bigint; }",
    "export as namespace __proto__; export function q(): bigint;",
    "export as namespace module; export function q(): bigint;",
    "export as namespace define; export function q(): bigint;",
    "export as namespace globalThis; export function q(): bigint;",
    "export as namespace Infinity; export function q(): bigint;"
  ].all invalidDeclaration = true := by rfl'

private def readBranch (text : String) := (Reader.items (letters text)).bind Reader.loader

example : readBranch branch = some (letters "Cost") := by rfl'

-- Alternate tests and writes can change priority, laziness or the frame.
private def loader (cond write marked publish last : String) := readBranch
  ("if (" ++ cond ++ ") { " ++ write ++ " } else if (" ++ marked ++ ") { " ++
    publish ++ " } else { " ++ last ++ " }")
private def cjs := "typeof module === 'object' && module !== null"
private def write := "module.exports = factory();"
private def amd := "typeof define === 'function' && define.amd"
private def register := "define([], factory);"
private def globalWrite := "globalThis.Cost = factory();"

example : loader cjs write amd register globalWrite = some (letters "Cost") := by rfl'
example : loader "typeof module === 'object'" write amd register globalWrite = none := by rfl'
example : loader "typeof module == 'object' && module !== null" write amd register globalWrite =
    none := by rfl'
example : loader cjs "exports = factory();" amd register globalWrite = none := by rfl'
example : loader cjs write "typeof define === 'function'" register globalWrite = none := by rfl'
example : loader cjs write amd "define([], factory());" globalWrite = none := by rfl'
example : loader cjs write amd "define(['dependency'], factory);" globalWrite = none := by rfl'
example : loader cjs write amd register "this.Cost = factory();" = none := by rfl'
example : loader cjs write amd register "globalThis.Cost = factory(); factory();" = none := by rfl'

private def returned (text : String) := (Reader.items (letters text)).bind Reader.literal
example : returned "return { quote, factor, };" = some [letters "quote", letters "factor"] :=
  by rfl'
example : [
    "return\n{ quote };", "return\r{ quote };", "return\r\n{ quote };", "return {};",
    "return { quote, quote };", "return { quote: factor };", "return { quote_ensures };",
    "return { __proto__ };", "return { ...obj };", "return { quote }; 1n;"
  ].all (fun text => (returned text).isNone) = true := by rfl'
example : Reader.items (letters "function quote() { return 01n; }") = none := by rfl'
example : Reader.items (letters "function quote() { return 0x10n; }") = none := by rfl'
example : Reader.items (letters "(x)\r\n=> x") = none := by rfl'
example : Reader.items (letters "(x) /*...*/ => x") = none := by rfl'

private def factory (script : String) : Option File := do
  let items ← Reader.items (letters script)
  let body ← Reader.factoryBody false 150 (items.length + 1) items
  let s : Surface := ⟨letters "Cost", [⟨letters "quote", 1⟩]⟩
  build s ⟨s, s.alias, body⟩

private def admitted (script : String) := (factory script).isSome

private def identity := "function quote(x) { return x; }"
private def post := "function quote_ensures(x, r) { return r === x; }"
private def done := "return { quote };"
example : admitted (identity ++ post ++ done) = true := by rfl'
example : admitted (identity ++ done) = false := by rfl'
example : admitted (identity ++ identity ++ post ++ done) = false := by rfl'
example : admitted (identity ++ post ++ "function unused(x){return x;}" ++ done) = false :=
  by rfl'
example : admitted (identity ++ post ++ "function unused_ensures(x,r){return r===x;}" ++ done) =
    false := by rfl'
-- An unreachable private helper still has a verdict and an exact counterexample.
example : (factory (identity ++ post ++ "function unused(x){return x;}" ++
    "function unused_ensures(x,r){return r===x+1n;}" ++ done)).map File.verdicts =
    some [none, some ⟨letters "unused", [0], 0, 1⟩] := by rfl'
example : admitted ("function quote(x) { return\n x; }" ++ post ++ done) = false := by rfl'
example : admitted ("function quote(x) { return external(x); }" ++ post ++ done) = false :=
  by rfl'
example : admitted ("function quote(x: bigint) { return x; }" ++ post ++ done) = false :=
  by rfl'
example : admitted (identity ++ "function quote_ensures(x,r){return r==x;}" ++ done) = false :=
  by rfl'

end ECMA.UMD.Tests
