import JsxContracts

namespace JsxReducerTests
open Source
open ECMA.JSX
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private def child := "(typeof b === \"string\" ? BigInt(b.length) : b)"
private def weighted := "-2n * a + 3n * " ++ child ++ " - 7n"

private def moduleText (typed : Bool) (callback : String) (rhs := "7n-2n*x") :=
  let head := Reader.withReducer typed false false callback "0n"
  let sig := if typed then "(x:bigint):bigint" else "(x)"
  let post := if typed then "(x:bigint,result:bigint):boolean" else "(x,result)"
  let tree := if typed then "<box value={x}>{x+1n}🙂</box>"
    else "h(\"box\",{value:x},x+1n,\"\\uD83D\\uDE42\")"
  letters (head ++ "\nexport function use" ++ sig ++ "{return " ++ tree ++ ";}" ++
    "function use_ensures" ++ post ++ "{return result===" ++ rhs ++ ";}")

private def pair (expr rhs : String) := check (moduleText true expr rhs) (moduleText false expr rhs)

example : ProgramCorrect (moduleText true weighted) (moduleText false weighted) :=
  program_iff.mp (by decide +kernel)

-- A reducer returning its accumulator ignores the numeric value of
-- both evaluated children. A constant callback resets the subtotal.
example : pair "a" "x" = true := by decide +kernel
#guard pair "-4n" "-4n"
#guard pair ("2n*a+" ++ child ++ "-" ++ child) "4n*x"
#guard pair ("a+a-" ++ child ++ "*2n+1n") "-5n"
#guard pair ("((" ++ child ++ "))") "2n"
#guard pair ("a-a+" ++ child ++ "-3n") "-1n"

-- Offset is preserved, slope differs. Agreement at zero is insufficient.
private def bad := "7n-5n*x"
private def wrong (typed : Bool) := moduleText typed weighted bad
example : ¬ProgramCorrect (wrong true) (wrong false) := by
  rw [← program_iff]
  decide +kernel

-- An output which only agrees on a subset of inputs cannot replace the
-- callback. A changed conversion or injected side effect must fail closed.
example : readPair (moduleText true weighted) (moduleText false ("2n*a+" ++ child)) = none :=
  by decide +kernel
#guard readTS (moduleText true "a+b") |>.isNone
#guard readTS (moduleText true "a+result") |>.isNone
#guard readTS (moduleText true "a*result") |>.isNone
#guard readTS (moduleText true "a*2n + (a++, 0n)") |>.isNone
#guard readTS (moduleText true "a++") |>.isNone
#guard readTS (moduleText true "a--1n") |>.isNone
#guard readTS (moduleText true ("a*" ++ child)) |>.isNone
#guard readTS (moduleText true ("a/" ++ child)) |>.isNone
#guard readTS (moduleText true "process()") |>.isNone
#guard readTS (moduleText true "a * 01n") |>.isNone
#guard readJS (moduleText false "a * 02n") |>.isNone
#guard readTS (moduleText true (weighted.replace "BigInt" "Number")) |>.isNone
#guard readJS (moduleText false (weighted.replace "b.length" "b.byteLength")) |>.isNone
#guard readJS (moduleText false (weighted.replace "typeof b" "typeof a")) |>.isNone
#guard readTS (moduleText true (weighted.replace ": b)" ": 0n)")) |>.isNone
#guard readTS (moduleText true (weighted.replace "===" "==")) |>.isNone

end JsxReducerTests
