import ProjectJavaScript

/- A local alias is erased. The entry module keeps a named import and
   calls the exported arrow twice. Also check malformed module pairings
   without the CLI's file discovery and byte comparison. -/
namespace ProjectJavaScriptTests
open Source Source.Project

private def deps (name : String) := "import { next } from \"./" ++ name ++ ".js\";"
private def file (name imports body : String) : Module :=
  ⟨letters name, letters (imports ++ body), (letters imports).length⟩

private def lib := file "scalar" "" (
  "export type Amount = bigint;\n" ++
  "export const next = (v: Amount): Amount => v + 1n;\n" ++
  "function next_ensures(v: Amount, r: Amount): boolean {return r === v + 1n;}\n")
private def main := file "entry" (deps "scalar") (
  "\nexport function twice(v: bigint): bigint { return next(next(v)); }\n" ++
  "function twice_ensures(v: bigint, r: bigint): boolean { return r === v + 2n; }\n")

private def emittedLib (modifier op : String) := file "scalar" "" (
  modifier ++ "const next = (v) => v " ++ op ++ " 1n;\n" ++
  "function next_ensures(v, r) { return r === v + 1n; }\n")
private def emittedMain (name imports expr : String) := file name imports (
  "\nexport function twice(v) { return " ++ expr ++ "; }\n" ++
  "function twice_ensures(v, r) { return r === v + 2n; }\n")

private def js := emittedLib "export " "+"
private def app := emittedMain "entry" (deps "scalar") "next(next(v))"
private def original := [lib, main]
private def generated := [js, app]

example : Linked original (letters "entry") := by decide +kernel
example : Emission original generated := by decide +kernel
example : JavaScript.exportNames js.body = [letters "next"] := by decide +kernel
example : JavaScript.exportNames app.body = [letters "twice"] := by decide +kernel

-- Reject swapped, duplicated, missing and renamed files.
example : ¬ Emission original [app, js] := by decide +kernel
example : ¬ Emission original [js, js, app] := by decide +kernel
example : ¬ Emission original [js] := by decide +kernel
example : ¬ main.Emits { app with name := letters "renamed" } := by decide +kernel

-- Reject a missing export, a changed calculation and a different import.
example : ¬ lib.Emits (emittedLib "" "+") := by decide +kernel
example : ¬ lib.Emits (emittedLib "export " "-") := by decide +kernel
example : ¬ main.Emits (emittedMain "entry" (deps "scalar") "next(v)") := by decide +kernel
example : ¬ main.Emits (emittedMain "entry" "" "next(next(v))") := by decide +kernel
example : ¬ main.Emits (emittedMain "entry" (deps "other") "next(next(v))") := by decide +kernel
example : ¬ main.Emits
    (emittedMain "entry" "import { wrong } from './scalar.js';" "next(next(v))") := by decide +kernel

-- A valid split must end immediately after the last import semicolon.
example : ¬ main.Emits { app with offset := 0 } := by decide +kernel
example : ¬ main.Emits { app with offset := app.offset + 1 } := by decide +kernel
example : ¬ main.Emits { app with offset := app.offset - 1 } := by decide +kernel
example : ¬ main.Emits (emittedMain "entry" (deps "scalar" ++ "//;") "next(next(v))") := by
  decide +kernel

end ProjectJavaScriptTests
