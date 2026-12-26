import NamespaceProjectDirect

/- Consume the original compiler files in dependency order. Report both
   entry calls and every checked declaration, including private helpers
   and imported functions whose bodies might not be reached by main. -/
namespace NamespaceProjectCases
open ECMA.Namespaces.Project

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
def direct (chunks : List Chunk) (m : Chunk) (scope : Scope) (fn : Function)
    (xs : List Int) : Option Int := do
  _root_.guard (xs.length == fn.params.length)
  Direct.execute chunks stepLimit (.enter ⟨m,scope,fn.params,xs⟩ fn.body [])

open ECMA.Namespaces in
def exported (chunks : List Chunk) (route : Option (List ECMA.Ident)) (xs : List Int) : Option Int := do
  let m ← chunks.getLast?
  let root ← m.image.assigned
  let e ← Assignment.select m.image.table root (route.getD (Direct.entryRoute root))
  direct chunks m e.scope (← e.fn) xs

open ECMA.Namespaces in
def observe (chunks : List Chunk) (t : Table) (m : Chunk) (e : Entry)
    (q : Task) (xs : List Int) : IO String := do
  let some got := run concrete t stepLimit (start q.entry.scope q.body xs)
    | throw (IO.userError "failed linked call")
  let some want := run concrete t stepLimit (start q.entry.scope q.post xs)
    | throw (IO.userError "failed linked specification")
  unless got == q.actual.value xs && want == q.expected.value xs do
    throw (IO.userError "inconsistent symbolic expansion")
  let some actual := e.fn | throw (IO.userError "missing direct implementation")
  let some spec := lookup m.image.table e.scope (e.name ++ ECMA.Effect.ensures)
    | throw (IO.userError "missing direct specification")
  let some expected := spec.fn | throw (IO.userError "missing direct predicate")
  unless direct chunks m e.scope actual xs == some got &&
      direct chunks m e.scope expected xs == some want do
    throw (IO.userError "direct and linked results differ")
  return String.intercalate "," (xs.map toString) ++ "->" ++ toString got ++ "=" ++
    toString want ++ ":" ++ toString (got == want)

def inspect (manifest : String) : IO Unit := do
  let route :: stems := (← IO.FS.readFile manifest).splitOn "\n"
    | throw (IO.userError "empty manifest")
  let some f := readPair (← read stems ".ts") (← read stems ".js")
    | throw (IO.userError ("CommonJS project decode failed " ++ manifest))
  unless exported f.chunks none [] == f.main do
    throw (IO.userError "direct and linked main differ")
  IO.println ("modules " ++ String.intercalate "," (f.chunks.map (render ∘ Chunk.name)) ++
    " " ++ (f.main.map toString).getD "-")
  let path := if route.isEmpty then [] else (route.splitOn ".").map Source.letters
  for xs in inputs 1 do
    let some actual := f.invoke path xs | throw (IO.userError "unavailable public route")
    unless exported f.chunks (some path) xs == some actual do
      throw (IO.userError "direct and linked entry results differ")
    IO.println ("entry " ++ toString actual)
  let declarations := Direct.bodies f.chunks
  unless declarations.length == f.tasks.length do
    throw (IO.userError "missing original declaration")
  for (q,m,e) in f.tasks.zip declarations do
    unless q.entry.qualified == m.key ++ [46] ++ e.qualified do
      throw (IO.userError "reordered direct declaration")
    let name := render q.entry.qualified
    match q.failure with
    | none => IO.println ("ok " ++ name)
    | some w =>
      unless w.name == q.entry.qualified && w.returned != w.wanted do
        throw (IO.userError "inconsistent counterexample")
      IO.println ("bad " ++ name ++ " " ++ (← observe f.chunks f.table m e q w.inputs))
    for xs in inputs q.body.params.length do
      IO.println (← observe f.chunks f.table m e q xs)

end NamespaceProjectCases

def main (args : List String) : IO Unit := args.forM NamespaceProjectCases.inspect
