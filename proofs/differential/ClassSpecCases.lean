import ObjectClassSpecRead

/- Extract the observations from actual executions. The verifier's
   affine prediction and its counterexample must agree with these
   private slot reads, callback traces and scalar results. -/
namespace ClassSpecCases
open ECMA.Objects ECMA.Objects.Classes.Spec

private def inputs : List Int := [
  0, -1, 1, -3, 3, -77, 77,
  -(2^53 + 1), 2^53 + 1, -(2^130), 2^130, -(2^256 + 1), 2^256 + 1,
  -1000000000000000000000003, -1000000000000000000000004]

private def execute (file : File) (v : Int) : Option Observation := do
  let out ← file.program.invoke v (fun _ => {})
  extract v out

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported class pair " ++ stem))
    let witness := match f.counterexample with
      | some o => toString o.input
      | none => "-"
    IO.println s!"{stem} verify {f.verify} {witness}"
    if let some bad := f.counterexample then
      unless execute f bad.input == some bad && !f.holds bad do
        throw (IO.userError "counterexample was not reproducible")
    for v in inputs do
      let some o := execute f v | throw (IO.userError "incomplete class operation")
      unless o == observe f.program v do throw (IO.userError "inconsistent class observation")
      IO.println s!"{stem} {v} {o.result} {o.baseValue} {o.childValue} {o.calls} {f.holds o}"

end ClassSpecCases

def main := ClassSpecCases.run
