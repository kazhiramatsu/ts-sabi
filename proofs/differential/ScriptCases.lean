import ObjectScriptRead

/- Execute both parsed trees through the concrete ECMA operations,
   checking the symbolic summary as a third path. The JS probe can
   directly observe accessor dispatch, receiver identity and arguments,
   in addition to the result, reason and captured data cells. -/
namespace ScriptCases
open ECMA.Objects ECMA.Objects.Script

private def samples : List Int := [-(2^160), -11, -1, 0, 1, 7, 2^160]

private def callLine : Event → Option String
  | .call fn (.ref receiver) [] => some s!"get:{fn}:{receiver}"
  | .call fn (.ref receiver) [.prim (.big v)] => some s!"set:{fn}:{receiver}:{v}"
  | .call _ _ _ => some "unexpected-call"
  | _ => none

private def observeRun (reading : Option File) (f : File) (x : Int) :
    IO (Observation × String) := do
  let some out := runFile reading f.name x | throw (IO.userError "unsupported script execution")
  let some o := observe x f.indices out | throw (IO.userError "unsupported script observation")
  let events := out.events.filterMap callLine
  return (o, String.intercalate "," events)

private def opt (v : Option Int) := (v.map toString).getD "undefined"

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported script " ++ stem))
    let src := readTS ts
    let dst := readJS js
    IO.println s!"{stem} verify {f.verify}"
    for x in samples do
      let (o, log) ← observeRun src f x
      let actual ← observeRun dst f x
      unless actual == (o, log) && o == f.observation x do
        throw (IO.userError "script source, emission and summary disagree")
      let result := s!"{opt o.result} {o.threw} {opt o.reason}"
      let cells := String.intercalate "," (o.cells.map toString)
      IO.println s!"{stem} {x} {result} [{cells}] {f.holds o} [{log}]"

end ScriptCases

def main := ScriptCases.run
