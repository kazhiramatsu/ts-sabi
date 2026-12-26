import SourceProgram

/- Test the semantic reader directly. These cases must remain safe even
   when the Rust translator rejects the original file before invoking Lean. -/
namespace LexicalTests
open Source

private def verdict (code : String) (args : List Scalar.Datum) : Option Verdict := do
  let text := letters code
  let ds ← declarationsOf text
  Scalar.judge text ds 0 1 args

private def identity (separator : String) : String :=
  "export function id(x: bigint): bigint | undefined { return" ++ separator ++
  " x; } function id_ensures(x: bigint, result: bigint | undefined): boolean { return result === x; }"

-- The return annotation permits undefined, so type checking alone cannot
-- detect a newline that makes the implementation return without a value.
example : verdict (identity "/*same line*/") [.big 7] = some .accepted := by decide +kernel
example : verdict (identity "\n") [.big 7] = none := by decide +kernel
example : verdict (identity "\r") [.big 7] = none := by decide +kernel
example : verdict (identity "\r\n") [.big 7] = none := by decide +kernel
example : verdict (identity "\u2028") [.big 7] = none := by decide +kernel
example : verdict (identity "\u2029") [.big 7] = none := by decide +kernel
example : verdict (identity "/*\n*/") [.big 7] = none := by decide +kernel
example : verdict (identity "/*\u2029*/") [.big 7] = none := by decide +kernel
example : verdict (identity "// hidden\n") [.big 7] = none := by decide +kernel

private def present (separator : String) : Option Verdict :=
  verdict ("export function isPresent(x: bigint | null): boolean { return x!" ++ separator ++
    "== null; } function isPresent_ensures(x: bigint | null, result: boolean): boolean " ++
    "{ return result === (x !== null); }") [.union (.big 7)]

-- The non-null assertion in x! == null vanishes at runtime. The comparison
-- is false for 7n, while x !== null would have satisfied the contract.
example : present "" = some .accepted := by decide +kernel
example : present " " = some .rejected := by decide +kernel
example : present "\t" = some .rejected := by decide +kernel
example : present "/*same line*/" = some .rejected := by decide +kernel
example : present "// hidden\n" = some .rejected := by decide +kernel

-- The alternative parse would silently turn a newline and a second
-- statement into addition on the return path.
private def nextLine (sep : String) : Option Verdict :=
  verdict ("function f(x: number): number { return x" ++ sep ++ "! + 1; }
    function f_ensures(x: number, result: number): boolean { return result === x; }") [.num (.ord 0)]

example : nextLine "" = some .rejected := by decide +kernel
example : nextLine "\n" = none := by decide +kernel
example : nextLine " /*\n*/ " = none := by decide +kernel
example : nextLine "\u2028" = none := by decide +kernel
example : nextLine "// hidden\n " = none := by decide +kernel

private def minus (op : String) : Option Verdict :=
  verdict ("export function id(x: bigint): bigint { return " ++ op ++ "x; }" ++
    " function id_ensures(x: bigint, result: bigint): boolean { return result === x; }") [.big 7]

-- Prefix decrement returns 6n on 7n. Two negations return the original value.
example : minus "--" = none := by decide +kernel
example : minus "- -" = some .accepted := by decide +kernel
example : minus "-/*gap*/-" = some .accepted := by decide +kernel

private def guardBody (expr : String) : Option Primitive.Expr := do
  let text := letters ("export function isBig(x: bigint | null): x is bigint { return " ++ expr ++ "; }")
  let ds ← declarationsOf text
  let p ← predicate text ds 0
  some p.body

-- !x === null compares a Boolean with null and always returns false.
-- Treating it as !(x === null) would incorrectly verify this type guard.
example : guardBody "!x === null" = none := by decide +kernel
example : guardBody "!!x !== null" = none := by decide +kernel
example : guardBody "!(x === null)" = some (.neg (.missing .null)) := by decide +kernel
example : guardBody "!false && x !== null" =
    some (.both (.neg (.lit false)) (.neg (.missing .null))) := by decide +kernel

-- Every statement at module level has to be consumed, including statements
-- before the first function or after a type alias without a semicolon.
example : verdict ("type Value = bigint\n" ++ identity " ") [.big 7] = some .accepted := by
  decide +kernel
example : (entries (letters ("{function omitted(): never {throw 0;} omitted();}\n" ++
    identity " "))).isNone = true := by decide +kernel
example : (entries (letters ("type Value = bigint\nthrow 0;\n" ++ identity " "))).isNone = true := by
  decide +kernel
example : (entries (letters (identity " " ++ "\nthrow 0;"))).isNone = true := by decide +kernel

private def discarded (operation : String) : Option Verdict :=
  verdict ("function step(x:bigint):bigint { " ++ operation ++
    " } function step_ensures(x:bigint,result:bigint):boolean {return result === 7n;}") [.big 0]

example : discarded "void (1n / x); return 7n;" =
    some (.implementation .divisor) := by decide +kernel
example : discarded "return void (1n / x),7n;" =
    some (.implementation .divisor) := by decide +kernel
example : discarded "; debugger; return true ? 1n : 1n / x, 7n;" =
    some .accepted := by decide +kernel
example : discarded "return void (1n / x), 2n ** -1n;" =
    some (.implementation .divisor) := by decide +kernel
example : discarded "const y = 1n, 7n; return 7n;" = none := by decide +kernel
example : discarded "return ++x, 7n;" = none := by decide +kernel

private def withType (declarations : String) := entries (letters (declarations ++ identity " "))

example : ((withType "interface X {x: bigint;} interface Y extends X {y:bigint;} ;").map
    List.length) = some 2 := by decide +kernel
example : (withType "interface X {x: bigint;} throw 0;").isNone = true := by decide +kernel
example : (withType "interface X {x: bigint;} interface X {y: bigint;}").isNone =
    true := by decide +kernel
example : (withType "interface A extends B, function skip() {return true;}").isNone =
    true := by decide +kernel
example : ((withType "interface X {x: bigint;} function extra():bigint{return 0n;}").map
    List.length) = some 3 := by decide +kernel

private def parameterKind (declarations annotation : String) : Option Scalar.Kind := do
  let (es, types) ← moduleParts (letters (declarations ++
    "function keep(arg: " ++ annotation ++ ", x:bigint):bigint {return x;}"))
  let [fn] := es | none
  let [first, _] := fn.paramTypes | none
  Scalar.readKind types 20 first

example : parameterKind "type T = string; type Keep<T> = ((T));" "Keep<bigint>" =
    some .big := by decide +kernel
example : parameterKind "type A<T> = readonly T[];" "A<boolean>" =
    some (.array .bool) := by decide +kernel
example : parameterKind "" "ReadonlyArray<string>" = some (.array .str) := by decide +kernel
example : (parameterKind "interface D<T, U>{ T: T; b: U; }" "D<bigint,string>").isSome =
    true := by decide +kernel
example : parameterKind "type A<T> = T;" "A" = none := by decide +kernel
example : parameterKind "type A<T> = T;" "A<string,number>" = none := by decide +kernel
example : parameterKind "type A<T,T> = T;" "A<bigint,number>" = none := by decide +kernel
example : parameterKind "type A<T> = T;" "A<A<bigint>>" = none := by decide +kernel
example : parameterKind "type A<T> = T\nthrow 1n;" "A<bigint>" = none := by decide +kernel
example : parameterKind "type ReadonlyArray<T> = T;" "ReadonlyArray<bigint>" =
    none := by decide +kernel

end LexicalTests
