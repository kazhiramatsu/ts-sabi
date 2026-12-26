import ObjectEnumMode

namespace ConstEnumCases
open ECMA.Objects ECMA.Objects.Enums

private def inputs : List Int := [-(2^180), -11, -1, 0, 1, 4, 9, 2^180]

private def value : Atom → String
  | .text s => "s" ++ String.ofList (s.map (fun c => Char.ofNat c.toNat))
  | .number i => s!"n{i.val}"

private def constants (tests : List (Erased.Test Atom)) (yes no : Erased.Term Integer) :
    List String :=
  let comparisons := tests.map fun t => value t.left
  let literals := fun (e : Erased.Term Integer) => e.occurrences.map fun i => value (.number i)
  comparisons ++ literals yes ++ literals no

private def observed (tests : List (Erased.Test Atom)) (yes no : Erased.Term Integer) :
    List String :=
  let rec trace (tests : List (Erased.Test Atom)) : List String :=
    match tests with
    | [] => yes.occurrences.map (fun i => value (.number i))
    | t :: tail =>
      value t.left :: (if t.answer then trace tail else no.occurrences.map (fun i => value (.number i)))
  trace tests

private def evaluate (run : Action (List Int)) : IO (List Int) := do
  let some out := run (fun _ => {}) | throw (IO.userError "unsupported execution")
  let .ok results := out.result | throw (IO.userError "unexpected abrupt completion")
  unless out.events.isEmpty do throw (IO.userError "unexpected enum writes")
  return results

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected const enum modules")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some (.erased f) := EnumMode.readPair ts js |
      throw (IO.userError ("unsupported const enum pair " ++ stem))
    let src ← evaluate (Erased.runTS ts f.name inputs)
    let dst ← evaluate (Erased.runJS js f.name inputs)
    unless src == dst && dst == inputs.map (fun x => (f.observe x).result) do
      throw (IO.userError "TS/JS/summary mismatch")
    let p := f.program
    IO.println s!"{stem} verify {f.verify}"
    IO.println s!"{stem} constants {String.intercalate "|" (constants p.tests p.yes p.no)}"
    let log := String.intercalate "|" (observed p.tests p.yes p.no)
    for (x, v) in inputs.zip dst do
      IO.println s!"{stem} {x} {v} {f.holds ⟨x, v⟩} {log}"

end ConstEnumCases

def main := ConstEnumCases.run
