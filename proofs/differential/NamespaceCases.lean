import NamespaceProgram

/- No compiler output is instrumented until both source texts have been
   read by the proof decoder. Compare each function, including private
   declarations, and independently submit every generated failure. -/
namespace NamespaceCases
open ECMA.Namespaces

def label (name : List Nat) := String.ofList (name.map Char.ofNat)

def values : List Int := [0,1,2,3,-1,-7,2^89 + 1,-(2^140 + 73)]

def arguments : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => values.flatMap fun x => (arguments n).map (x :: ·)

def observation (t : Table) (q : Task) (xs : List Int) : IO String := do
  let some got := run concrete t stepLimit (start q.entry.scope q.body xs)
    | throw (IO.userError "incomplete concrete execution")
  let some want := run concrete t stepLimit (start q.entry.scope q.post xs)
    | throw (IO.userError "incomplete concrete postcondition")
  unless got == q.actual.value xs && want == q.expected.value xs do
    throw (IO.userError "inconsistent symbolic execution")
  return String.intercalate "," (xs.map toString) ++ "->" ++ toString got ++ "=" ++
    toString want ++ ":" ++ toString (got == want)

def inspect (stem : String) : IO Unit := do
  let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
  let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
  let some f := readPair ts js | throw (IO.userError ("namespace decode failed " ++ stem))
  IO.println ("module " ++ String.intercalate "," (f.names.map label) ++ " " ++
    (f.main.map toString).getD "-")
  for q in f.tasks do
    let name := label q.entry.qualified
    match q.failure with
    | none => IO.println ("ok " ++ name)
    | some w =>
      unless w.name == q.entry.qualified && w.returned != w.wanted do
        throw (IO.userError ("spurious witness " ++ name))
      IO.println ("bad " ++ name ++ " " ++ (← observation f.table q w.inputs))
    for xs in arguments q.body.params.length do
      IO.println (← observation f.table q xs)

end NamespaceCases

def main (args : List String) : IO Unit := args.forM NamespaceCases.inspect
