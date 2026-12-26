import ScalarTemplateLaws
import JavaScript
import ProjectModule
import NumberToken
import SourceCalls

namespace ScalarTemplateTests
set_option maxRecDepth 8192
open Source Scalar JSText

private def ts (expr : String) := letters
  ("export function echo(x: string): string { return " ++ expr ++ "; }" ++
   "function echo_ensures(x: string, r: string): boolean { return r === x; }")

private def js (expr : String) := letters
  ("export function echo(x) { return " ++ expr ++ "; }" ++
   "function echo_ensures(x, r) { return r === x; }")

private def original := ts "`${x}`"
private def emitted := js "`${x}`"
private def ds := (declarationsOf original).getD []
private def fs := (Scalar.library original ds).getD []

example : JavaScript.Agrees original emitted ds :=
  ⟨by decide +kernel, by decide +kernel,
    ⟨fs, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

example : JavaScript.library original (js "`${x}!`") ds ≠ some fs := by decide +kernel

-- Empty head and tail occurrences bracket any literals appearing in the hole.
private def holes := ts "`${1n === 1n ? 'a' : 'b'}${x.charAt(2)}`"
example : strings holes = some [[], [97], [98], [], []] := by decide +kernel
example : integers holes = some [1, 1] := by decide +kernel
example : numberTokens holes = some [letters "2"] := by decide +kernel
example : lex holes = none := by decide +kernel
example : (entries holes).isSome = true := by decide +kernel

private def call (expr : String) (units : Units := [0xd800]) := do
  let text := letters ("function f(x: string): string { return " ++ expr ++ "; }")
  let decls ← declarationsOf text
  Scalar.invoke text decls 0 [.str units]

example : call "`${x}`" = some (.ok (.str [0xd800])) := by rfl'
example : call "`a${x}b${x}c`" = some (.ok (.str [97,0xd800,98,0xd800,99])) := by rfl'
example : call "`\\${x}\\``" = some (.ok (.str [36,123,120,125,96])) := by rfl'
example : call "`a\r\nb\rc`" = some (.ok (.str [97,10,98,10,99])) := by rfl'
example : call "`\\uD800`.concat('\\uDC00')" = some (.ok (.str [0xd800,0xdc00])) := by rfl'
example : call "`${/* } ` */ x}`" = some (.ok (.str [0xd800])) := by rfl'
example : call "x.concat()" = some (.ok (.str [0xd800])) := by rfl'
example : call "x.concat('b','c','d')" = some (.ok (.str [0xd800,98,99,100])) := by rfl'
example : call "x.concat('b', x[100])" = some (.error .bounds) := by rfl'
example : call "`${x[100]}`" = some (.error .bounds) := by rfl'
example : call "`${true}`" = none := by rfl'
example : call "`${1n}`" = none := by rfl'
example : call "`${x.length}`" = none := by rfl'
example : call "x.concat(1)" = none := by rfl'
example : call "x.concat(...[x])" = none := by rfl'
example : call "String.raw`${x}`" = some (.ok (.str [0xd800])) := by rfl'
example : call "String.raw`\\n${x}\\n${x}`" =
    some (.ok (.str [92,110,0xd800,92,110,0xd800])) := by rfl'
example : call "String.raw`a\r\nb\rc`" = some (.ok (.str [97,10,98,10,99])) := by rfl'
example : call "String.raw`\\\r\n\\xG`" = some (.ok (.str [92,10,92,120,71])) := by rfl'
example : call "String.raw`\\${x}\\``" = some (.ok (.str [92,36,123,120,125,92,96])) := by rfl'
example : call "String.raw`${1n}`" = none := by rfl'
example : call "bad.String.raw`${x}`" = none := by rfl'
example : call "String?.raw`${x}`" = none := by rfl'
example : (entries (letters
  "function f(String: string): string { return String.raw`bad`; }")).isNone = true := by rfl'
example : call "tag`${x}`" = none := by rfl'
example : call "tag /*\n*/ `${x}`" = none := by rfl'
example : call "`${x}``bad`" = none := by rfl'
example : call "`${`nested`}`" = none := by rfl'
example : call "`${ {x}.x }`" = none := by rfl'
example : call "`${}`" = none := by rfl'
example : call "`\\01`" = none := by rfl'
example : call "`\\u{110000}`" = none := by rfl'
example : call "`${x`" = none := by rfl'
example : call "\n`${x}`" = none := by rfl'
example : call "/*\n*/`${x}`" = none := by rfl'

-- A call within a substitution remains visible to the source call graph.
private def withCall := ts "`${echo(x)}`"
example : declaredCalls withCall ds = some [(0, 0)] := by decide +kernel

private def pre := letters "import {key} from './dep.js';"
example : (Source.Project.Module.mk (letters "main") (pre ++ original) pre.length).Valid := by
  decide +kernel
private def badPre := letters "import {key} from `./dep.js`;"
example : (Source.Project.Module.mk (letters "main") (badPre ++ original) badPre.length).imports =
    none := by decide +kernel

-- The last argument's error precedes the capacity check of a single call.
example (s : Units) : (concatTextArgs (.ret s) [.ret [1], .fail .bounds]).execute =
    .error .bounds :=
  concatTextArgs_argument_fault (.ret s) [.ret [1]] [] (.fail .bounds)
    (s ++ [1]) .bounds rfl rfl

-- With two template holes the first hole overflows before the second starts.
example (s : Units) (h : s.length = limit - 1) :
    (concatTextArgs (concatTextArgs (.ret s) [.ret [1], .ret []])
      [.fail .bounds, .ret []]).execute = .error .textCapacity := by
  apply template_stops
  rw [template_hole, Term.execute_ret, Term.execute_ret]
  simp [Except.bind, h, limit]

end ScalarTemplateTests
