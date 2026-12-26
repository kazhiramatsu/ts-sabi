import NamespaceAssignment

/- The supplied routes and arguments are independent of the proof reader.
   The host probes the actual module.exports object on these same routes. -/
namespace NamespaceAssignmentCases
open ECMA.Namespaces.Assignment

def render (name : List Nat) := String.ofList (name.map Char.ofNat)

def inspect (stem : String) : IO Unit := do
  let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
  let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
  let some f := readPair ts js | throw (IO.userError ("CommonJS decode failed " ++ stem))
  IO.println (String.intercalate "." (f.path.map render) ++ " " ++ (f.main.map toString).getD "-")
  for line in (← IO.FS.readFile (stem ++ ".calls")).splitOn "\n" do
    let [route,arguments] := line.splitOn ":" | throw (IO.userError "invalid call")
    let path := if route.isEmpty then [] else (route.splitOn ".").map Source.letters
    let inputs := if arguments.isEmpty then [] else arguments.splitOn ","
    let some xs := inputs.mapM String.toInt? | throw (IO.userError "invalid bigint")
    IO.println (((f.invoke path xs).map toString).getD "-")

end NamespaceAssignmentCases

def main (args : List String) : IO Unit := args.forM NamespaceAssignmentCases.inspect
