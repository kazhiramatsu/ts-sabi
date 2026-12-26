import ImportTypeProgram

namespace ECMA.ImportTypes.Tests
open Source

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private def declarations (ty : String) := letters
  ("export type Check = boolean; export declare namespace Types { " ++
   "export namespace Nested { export type Money = " ++ ty ++ "; } }")

private def decl := declarations "(bigint | string) & bigint"

private def reference := r#"import("./types.js", { with: { "resolution-mode": "import" } }).Types.Nested.Money"#

private def ts (ref : String) (post : String) := letters ("type Cash = " ++ ref ++ r#";
export function twice(x: Cash): Cash { return 2n * x; }
function twice_ensures(x: Cash, r: bigint): import("./types.js").Check {
    return r === "# ++ post ++ "; }")

private def js (post : String) := letters (r#"
export function twice(x) { return 2n * x; }
function twice_ensures(x, r) { return r === "# ++ post ++ "; }")

private def yes := "x + x"
private def no := "x + x + x"
private theorem supported : (readTriple decl (ts reference yes) (js yes)).isSome = true := by rfl'
private def good := (readTriple decl (ts reference yes) (js yes)).get supported
private theorem paired : Corresponds decl (ts reference yes) (js yes) good :=
  readTriple_iff.mp (Option.some_get supported).symm

example : ProgramCorrect decl (ts reference yes) (js yes) := paired.allProved (by rfl')
example : CorrectAt decl (ts reference yes) (js yes) good 0 := paired.correctAt (by rfl')
example : Linked good.declaration good.source := paired.linked
example : (Reader.source (ts reference yes)).map SourceFile.table = Reader.emitted (js yes) :=
  paired.erased.1
example : exported good.table (letters "Cash") = none := by rfl'
example : exported good.table (letters "twice_ensures") = none := by rfl'
example : (exported good.table (letters "twice")).isSome = true := by rfl'
example : good.names = [letters "twice"] := by rfl'

private theorem fault : (readTriple decl (ts reference no) (js no)).isSome = true := by rfl'
private def bad := (readTriple decl (ts reference no) (js no)).get fault
private theorem wrong : Corresponds decl (ts reference no) (js no) bad :=
  readTriple_iff.mp (Option.some_get fault).symm
private def witness : Witness := ⟨letters "twice", [1], 2, 3⟩
private theorem hit : bad.verdicts[0]? = some (some witness) := by rfl'
example : CounterexampleAt decl (ts reference no) (js no) bad 0 witness := wrong.exposesAt hit
example : ¬ CorrectAt decl (ts reference no) (js no) bad 0 := wrong.refutedAt hit
example : ¬ ProgramCorrect decl (ts reference no) (js no) := wrong.refutedProgram hit
example : readTriple decl (ts reference yes) (js no) = none := by rfl'
example : Reader.emitted (ts reference yes) = none := by rfl'
example : Reader.source (js yes) = none := by rfl'

private def parse (text : String) := (Reader.items (letters text)).bind Reader.request

private def request (mode : Mode) : Request :=
  ⟨letters "./types.js", mode, ["Types", "Nested", "Money"].map letters⟩

example : parse reference = some (request .esm) := by rfl'
example : parse "import('./types.js').Types.Nested.Money" = some (request .inferred) := by rfl'
example : parse "import('./types.js', { with: { 'resolution-mode':'require', }, }).Types.Nested.Money" =
    some (request .cjs) := by rfl'
example : (request .esm).resolve = some sibling := by rfl'
example : parents [] (request .esm).qualified =
    [[letters "Types"], [letters "Types", letters "Nested"]] := by rfl'
example : ({request .esm with specifier := letters "./other.js"}).resolve = none := by rfl'

example : [
    "import('./types.js')", "import('./types.js').", "import('./types.js').Types..Money",
    "import('./types.js').Types['Money']", "typeof import('./types.js').Types.Money",
    "import('./types.js', {'with':{'resolution-mode':'import'}}).Types.Money",
    "import('./types.js', {assert:{'resolution-mode':'import'}}).Types.Money",
    "import('./types.js', {with:{'resolution-mode':'default'}}).Types.Money",
    "import('./types.js', {with:{type:'json'}}).Types.Money",
    "import('./types.js', {with:{}}).Types.Money",
    "import('./types.js', {with:{'resolution-mode':'import', 'resolution-mode':'import'}}).Money",
    "import('./types.js', {with:{'resolution-mode':'import'}, extra:0}).Money"
  ].all (fun text => (parse text).isNone) = true := by rfl'

example : [
    "type Cash = bigint;", "export declare const Cash: bigint;",
    "export type Cash = bigint; export type Cash = string;",
    "export namespace N { type Cash = bigint; export { Cash }; }",
    "export namespace N { export type X = bigint; } export type N = bigint;",
    "export namespace N { export type X = bigint; export type X = bigint; }",
    "export type Cash = someOtherModule.Cash;", "export type Cash = any;",
    "/// <reference path='other.d.ts'/>\nexport type Cash = bigint;"
  ].all (fun text => (Reader.declaration (letters text)).isNone) = true := by rfl'

private def typed (table : List Nat) (ref : String) : Bool :=
  (Reader.declaration table).any fun d =>
    (Reader.source (ts ref yes)).any fun src => src.check d

example : typed (letters ("export type Check = boolean; export declare namespace Types { " ++
    "namespace Nested { type Money = bigint; } }")) reference = true := by rfl'
example : typed (declarations "bigint | bigint") reference = true := by rfl'
example : typed (declarations "bigint | number") reference = false := by rfl'
example : typed (declarations "never") reference = false := by rfl'
example : typed decl "import('./types.js').Types.Money" = false := by rfl'
example : typed decl "import('./types.js').Types.Nested" = false := by rfl'
example : typed decl "import('./types.js').Types.Nested.Price" = false := by rfl'
example : typed decl "import('./other.js').Types.Nested.Money" = false := by rfl'
example : typed decl "import('./types.js').Check" = false := by rfl'
example : readTriple decl (ts reference yes)
    (letters "import './types.js';" ++ js yes) = none := by rfl'
example : Reader.emitted (letters "export function f(x) { return\r\nx; }") = none := by rfl'

private def replacement := declarations "bigint"
private theorem replacementRead : (Reader.declaration replacement).isSome = true := by rfl'
private def exports := (Reader.declaration replacement).get replacementRead
private theorem linked : Linked exports good.source :=
  (good.source.check_iff exports).mp (by rfl')

example : ProgramCorrect replacement (ts reference yes) (js yes) :=
  (paired.allProved (by rfl')).replaceDeclaration paired
    (Option.some_get replacementRead).symm linked

end ECMA.ImportTypes.Tests
