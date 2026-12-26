import ForAwaitTests

open ECMA.ForAwait.Tests

private def describe : Result → String
  | .ok x => "ok " ++ toString x
  | .thrown x => "throw " ++ toString x
  | .typeError => "TypeError"
  | .unexpected => "unexpected"

def main (names : List String) : IO Unit := do
  for name in names do
    let some (result, trace, closed, ticks) := observe (name.splitOn "-")
      | throw (IO.userError ("unsupported iterator scenario " ++ name))
    IO.println (String.intercalate " " [name, describe result,
      String.intercalate "," (trace.map toString), toString closed, toString ticks])
