import NamespaceExport

/- Consume the original compiler files in dependency order. Report both
   entry calls and every checked declaration, including private helpers
   and imported functions whose bodies might not be reached by main. -/
namespace NamespaceExportCases
open ECMA.Namespaces.Export

def render (name : List Nat) := String.ofList (name.map Char.ofNat)

def inputs : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => ([0,1,2,3,-1,-7,2^89+1,-(2^140+73)] : List Int).flatMap fun x =>
      (inputs n).map (x :: ·)

def read (stems : List String) (ext : String) : IO Sources :=
  stems.mapM fun stem => do
    let some name := (System.FilePath.mk stem).fileName | throw (IO.userError "no module name")
    return (Source.letters name,Source.letters (← IO.FS.readFile (stem ++ ext)))

open ECMA.Namespaces in
def observe (t : Table) (q : Task) (xs : List Int) : IO String := do
  let some got := run concrete t stepLimit (start q.entry.scope q.body xs)
    | throw (IO.userError "failed linked call")
  let some want := run concrete t stepLimit (start q.entry.scope q.post xs)
    | throw (IO.userError "failed linked specification")
  unless got == q.actual.value xs && want == q.expected.value xs do
    throw (IO.userError "inconsistent symbolic expansion")
  return String.intercalate "," (xs.map toString) ++ "->" ++ toString got ++ "=" ++
    toString want ++ ":" ++ toString (got == want)

def inspect (manifest : String) : IO Unit := do
  let stems := (← IO.FS.readFile manifest).splitOn "\n"
  let some f := readPair (← read stems ".ts") (← read stems ".js")
    | throw (IO.userError ("ES module decode failed " ++ manifest))
  IO.println ("modules " ++ String.intercalate "," (f.modules.map (render ∘ Module.name)) ++
    " " ++ (f.main.map toString).getD "-")
  let some entry := f.modules.getLast? | throw (IO.userError "missing entry")
  for line in (← IO.FS.readFile (manifest ++ ".calls")).splitOn "\n" do
    let [route,arguments] := line.splitOn ":" | throw (IO.userError "invalid entry observation")
    let path := (route.splitOn ".").map Source.letters
    if arguments.startsWith "=" then
      let other := ((arguments.drop 1).toString.splitOn ".").map Source.letters
      let some a := select f.modules entry path | throw (IO.userError "missing first route")
      let some b := select f.modules entry other | throw (IO.userError "missing second route")
      IO.println ("same " ++ toString (decide (a = b)))
    else
      let raw := if arguments.isEmpty then [] else arguments.splitOn ","
      let some xs := raw.mapM String.toInt? | throw (IO.userError "invalid bigint")
      IO.println ("entry " ++ ((f.invoke path xs).map toString).getD "-")
  for q in f.tasks do
    let name := render q.entry.qualified
    match q.failure with
    | none => IO.println ("ok " ++ name)
    | some w =>
      unless w.name == q.entry.qualified && w.returned != w.wanted do
        throw (IO.userError "inconsistent counterexample")
      IO.println ("bad " ++ name ++ " " ++ (← observe f.table q w.inputs))
    for xs in inputs q.body.params.length do
      IO.println (← observe f.table q xs)

end NamespaceExportCases

def main (args : List String) : IO Unit := args.forM NamespaceExportCases.inspect
