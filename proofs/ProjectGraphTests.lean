import ProjectGraph
namespace ProjectGraphTests
open Source Source.Project
def file (name clauses body : String) : Module :=
  ⟨letters name, letters (clauses ++ "\n" ++ body), (letters clauses).length⟩

def a := file "a" "" "export function isA(x: string | bigint): x is string {return typeof x === 'string';}"
def b := file "b" "import {isA} from './a.js';" "export function isB(x:string|bigint): x is string { return isA(x); }"
def c := file "c" "import {isA} from './a.js'; import {isB} from './b.js';"
  "export function isC(x:string|bigint): x is string {return isA(x) || isB(x);}"
def bad := file "a" "import {isB} from './b.js';" "export function isA(x:string|bigint): x is string { return isB(x); }"
def privateA := file "a" "" "function isA(x:string|bigint): x is string {return typeof x === 'string';}"
def duplicate := file "b" "import {isA} from './a.js';import {isA} from './a.js';"
  "export function isB(x:string|bigint): x is string { return isA(x); }"
def forged := file "b" "import {isA, isMissing} from './a.js';"
  "export function isB(x:string|bigint): x is string { return isA(x); }"
def d := file "d" "" "export function isD(x:string|bigint): x is string {return typeof x === 'string';}"

example : Linked [a] (letters "a") := by decide +kernel
example : Linked [a, b, c] (letters "c") := by decide +kernel
example : ¬ Linked [] (letters "") := by decide +kernel
example : ¬ Linked [a, b, c] (letters "b") := by decide +kernel
example : ¬ Linked [b, a, c] (letters "c") := by decide +kernel
example : ¬ Linked [d, a, b, c] (letters "c") := by decide +kernel
example : ¬ Linked [a, a, b, c] (letters "c") := by decide +kernel
example : ¬ Linked [privateA, b] (letters "b") := by decide +kernel
example : ¬ Linked [b] (letters "b") := by decide +kernel
example : ¬ Linked [a, duplicate] (letters "b") := by decide +kernel
example : ¬ Linked [a, forged] (letters "b") := by decide +kernel
example : ¬ Linked [bad, b] (letters "b") := by decide +kernel
def ns := file "view" "import * as types from './a.js';"
  "export function view(x:string|bigint): x is string { return types.isA(x); }"
example : Linked [a,ns] (letters "view") := by decide +kernel
example : ¬ Linked [privateA,ns] (letters "view") := by decide +kernel
example : ¬ Linked [ns,a] (letters "a") := by decide +kernel

end ProjectGraphTests
