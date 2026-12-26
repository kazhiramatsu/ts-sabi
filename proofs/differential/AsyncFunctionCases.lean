import AsyncFunctionTests

namespace AsyncFunctionCases
open ECMA.Objects ECMA.AsyncFunctions ECMA.AsyncFunctions.Tests

private def value : Val → String
  | .prim .undef => "undefined"
  | .prim (.big n) => toString n ++ "n"
  | _ => "unexpected result"

private def showStatus : ECMA.Promises.Status → String
  | .pending _ => "pending"
  | .fulfilled v => value v
  | .rejected (.thrown v) => "reject:" ++ value v
  | .rejected _ => "unexpected rejection"

private def test (name : String) (body : Body) (counts : List Nat) : IO Unit := do
  for count in counts do
    let some (some status, events, last) := inspect body count
      | throw (IO.userError ("unsupported asynchronous execution in " ++ name))
    let seen := "[" ++ String.intercalate "," (events.map toString) ++ "]"
    IO.println (name ++ " " ++ toString count ++ " " ++ showStatus status ++ " " ++ seen ++
      " " ++ ((last.map toString).getD "-"))

def runCases : IO Unit := do
  test "done" .done [0]
  test "synchronous" synchronous [0]
  test "interrupted" interrupted [0, 1]
  test "twice" twice [0, 1, 2]
  test "thrown" thrown [0]
  test "effectThrew" effectThrew [0]
  test "rejected" rejected [0, 1]
  test "caught" caught [0, 1]
  test "cleanup" cleanup [0, 1]
  test "overrideReturn" overrideReturn [0, 1]
  test "overrideThrow" overrideThrow [0, 1]
  test "parent" parent [0, 1, 2]
  test "returnChild" returnChild [0, 1, 2]
  test "awaitChild" awaitChild [0, 1]
  test "thenable" thenable [0, 1, 2]
  test "getterFails" getterFails [0, 1]

end AsyncFunctionCases

def main : IO Unit := AsyncFunctionCases.runCases
