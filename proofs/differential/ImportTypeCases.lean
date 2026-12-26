import ImportTypeProgram

namespace ImportTypeCases
open ECMA.ImportTypes

private def display (name : List Nat) := String.ofList (name.map Char.ofNat)

private def inputs : List Int := [-(2^170), -9, -1, 0, 1, 7, 2^170]

private def vectors : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => inputs.flatMap fun x => (vectors n).map (x :: ·)

private def call (stem : String) (table : ECMA.Namespaces.Table) (q : ECMA.Namespaces.Task) :
    IO Unit := do
  let name := display q.entry.qualified
  let visible := (exported table q.entry.name).isSome
  let arity := q.body.params.length
  IO.println s!"{stem} {name} {visible} {arity} {q.failure.isNone}"
  let eval := fun fn args => ECMA.Namespaces.run ECMA.Namespaces.concrete table
    ECMA.Namespaces.stepLimit (ECMA.Namespaces.start q.entry.scope fn args)
  for args in vectors arity do
    let some out := eval q.body args | throw (IO.userError "Missing calculation")
    let some spec := eval q.post args | throw (IO.userError "Missing contract")
    unless out == q.actual.value args && spec == q.expected.value args do
      throw (IO.userError "Symbolic and concrete results differ")
    let text := String.intercalate "," (args.map toString)
    IO.println s!"{stem} {name} {text} {out} {out == spec}"

def run (args : List String) : IO Unit := do
  let decl :: paths := args | throw (IO.userError "Missing declaration path")
  let types := Source.letters (← IO.FS.readFile decl)
  for path in paths do
    let ts := Source.letters (← IO.FS.readFile (path ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (path ++ ".mjs"))
    let some f := readTriple types ts js | throw (IO.userError ("Mismatched import type " ++ path))
    let some table := Reader.emitted js | throw (IO.userError "Unreadable JS")
    let some stem := (System.FilePath.mk path).fileName | throw (IO.userError "No base name")
    IO.println s!"{stem} {f.count} {f.verify}"
    for q in f.tasks do call stem table q

end ImportTypeCases

def main := ImportTypeCases.run
