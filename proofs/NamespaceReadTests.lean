import NamespaceProgram

namespace ECMA.Namespaces
open Source

set_option maxRecDepth 7000
set_option maxHeartbeats 2000000

private def checked (s : String) := (readTS (letters s)).bind build

private def moduleWith (member : String) (use : String := "M.add(1n)") : String :=
  "namespace M { " ++ member ++ " }
   export function main(): bigint { return " ++ use ++ "; }
   function main_ensures(result: bigint): boolean { return result === 2n; }"

private def add := "export function add(x: bigint): bigint { return x + 1n; }"
private def spec := "function add_ensures(x: bigint, y: bigint): boolean { return y === x + 1n; }"

example : ((checked (moduleWith (add ++ spec))).map File.decideAll) = some true := by decide +kernel

-- Missing or extra obligations, duplicate initialization, inherited names
-- and a spec in the wrong scope must all be rejected.
example : [
    moduleWith add,
    moduleWith (add ++ spec ++ spec),
    moduleWith (add ++ spec ++ "function hidden(): bigint {return 0n;}"),
    moduleWith (add ++ spec ++ "function extra_ensures(y: bigint): boolean {return y === 0n;}"),
    moduleWith add ++ spec,
    moduleWith add ++ "namespace M {" ++ spec ++ "}",
    moduleWith (add ++ "function add_ensures(y: bigint): boolean {return y === 2n;}"),
    moduleWith (add ++ "function add_ensures(x: bigint, y: bigint): boolean {return y === y;}"),
    moduleWith ("namespace toString {" ++ add ++ spec ++ "}") "M.toString.add(1n)",
    moduleWith ("export namespace __proto__ {" ++ add ++ spec ++ "}") "M.__proto__.add(1n)"
  ].all (fun src => (checked src).isNone) = true := by decide +kernel

-- A member available in the IIFE's lexical environment need not exist
-- on its namespace object. Calls through parameters are not direct.
example : [
    moduleWith ("function add(x: bigint): bigint { return x + 1n; }" ++ spec),
    moduleWith (add ++ spec) "M.unknown(1n)",
    moduleWith (add ++ spec) "M.add()",
    moduleWith (add ++ spec) "M.add(1n, 2n)",
    moduleWith (add ++ spec) "M.add_ensures(1n, 2n)",
    moduleWith (add ++ spec) "M['add'](1n)",
    moduleWith (add ++ spec) "M.add?.(1n)",
    moduleWith (add ++ spec) "M.add(1n) / 1n",
    moduleWith ("export function add(M: bigint): bigint { return M + 1n; }" ++ spec),
    moduleWith ("export function add(x: bigint): bigint { return /*\n*/ x + 1n; }" ++ spec)
  ].all (fun src => (checked src).isNone) = true := by decide +kernel

example : checked (moduleWith
    ("export function add(x: bigint): bigint { return add(x); }" ++ spec)) = none := by
  decide +kernel

private def emitted (write : String := "M.add = add;") (base : String := "M || (M = {})")
    (arg : String := "M") (rhs : String := "x + 1n") : List Nat := letters
  ("var M; (function (" ++ arg ++ ") {
     function add(x) { return " ++ rhs ++ "; }" ++ write ++ "
     function add_ensures(x, y) { return y === x + 1n; }
   })(" ++ base ++ ");
   export function main() { return M.add(1n); }
   function main_ensures(result) { return result === 2n; }")

private def original := letters (moduleWith (add ++ spec))

example : (readPair original (emitted "M.add = add;")).isSome = true := by decide +kernel

example : [emitted "", emitted "M.sub = add;", emitted "P.add = add;", emitted "M.add = sub;",
    emitted "M.add = add;" "M || (P = {})", emitted "M.add = add;" "P || (M = {})",
    emitted "M.add = add;" "M || (M = {})" "P",
    emitted "M.add = add;" "M || (M = {})" "M" "x - 1n",
    emitted "M.add = add;" "M || (M = {})" "M" "\nx + 1n"
  ].all (fun js => (readPair original js).isNone) = true := by decide +kernel

private def jsChild (init : String) := letters
  ("export var A; (function (A) { let B; (function (B) {
     function x() { return 7n; } B.x = x;
     function x_ensures(y) { return y === 7n; }
   })(" ++ init ++ "); })(A || (A = {}));")

example : (readJS (jsChild "B = A.B || (A.B = {})")).isSome = true := by decide +kernel

example : ["C = A.B || (A.B = {})", "B = A.C || (A.B = {})",
    "B = A.B || (C.B = {})", "B = A.B || (A.C = {})", "B = A.B || (A.B = null)"
  ].all (fun init => (readJS (jsChild init)).isNone) = true := by decide +kernel

end ECMA.Namespaces
