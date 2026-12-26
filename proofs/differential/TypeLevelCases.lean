import TypeLevel

namespace TypeLevelCases
open Source.TypeLevel

private def display (name : Name) := String.ofList (name.map Char.ofNat)

-- render quotes tabs, CR, LF and non-ASCII code units. Thus TSV preserves
-- arbitrary string literals, including the empty string and surrogates.
private def observe (index : Nat) (t : Task) (row : Row) : IO (Option Witness) := do
  let a := row.actual
  let b := row.expected
  let fst := Direct.assignable a b
  let snd := Direct.assignable b a
  let failure := row.failure t.name
  unless failure.isNone == (fst && snd) do
    throw (IO.userError "Type witness disagrees with directional assignments")
  let problem := match failure with
    | none => ["-","-"]
    | some w => [toString w.reverse,display w.offending]
  let fields := [toString index,display t.name,toString fst,toString snd,
    display (render a),display (render b)] ++ problem ++ row.inputs.map (display ∘ render)
  IO.println (String.intercalate "\t" fields)
  return failure

def run (paths : List String) : IO Unit := do
  for (path,index) in paths.zipIdx do
    let text := Source.letters (← IO.FS.readFile path)
    if path.endsWith ".reject.ts" then
      unless (read text).isNone do
        throw (IO.userError ("Unsupported input unexpectedly accepted " ++ path))
      IO.println s!"rejected {index}"
      continue
    let some file := read text | throw (IO.userError ("Unsupported type exercise " ++ path))
    let mut failures : List (Option Witness) := []
    for t in file.tasks do
      let mut first := none
      for row in t.rows do
        let bad ← observe index t row
        if first.isNone then first := bad
      failures := first :: failures
    unless failures.reverse == file.verdicts do
      throw (IO.userError "First failing rows differ from the verdicts")

end TypeLevelCases

def main := TypeLevelCases.run
