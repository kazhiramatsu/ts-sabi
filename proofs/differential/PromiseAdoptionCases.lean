import PromiseAdoptionLaws

namespace PromiseAdoptionCases
open ECMA.PromiseAdoption
open ECMA.Promises (Job Outcome PromiseEvent)

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def outcome : Outcome → Option String
  | .ok (.prim (.big n)) => some s!"ok({n})"
  | .error (.thrown (.prim (.big n))) => some s!"throw({n})"
  | _ => none

-- Promise creation indices are resolver cell indices. During a thenable
-- job, the fresh cell for the same target corresponds to the implicit
-- throwaway native .then result observed by V8's promise hooks.
private def dispatchId : Job → Option Nat
  | .reaction (.handlers pair _ _) _ | .reaction (.adopt pair) _ => some pair.cell
  | .thenable target _ 0 => do
    let i := (target - 1) / 3
    _root_.guard (target == ECMA.PromiseChains.promise i)
    return i
  | _ => none

private def argumentLog : PromiseEvent → Option (List Int)
  | .handler _ (.ok (.prim (.big n))) | .handler _ (.error (.thrown (.prim (.big n)))) => some [n]
  | .handler _ _ => none
  | _ => some []

private def describe (f : File) (x : Int) : Option String := do
  let report ← runFile (some f) f.name x
  _root_.guard (report.last.jobs.isEmpty && report.seen.length == f.turns x)
  let result ← match report.last.promises (ECMA.PromiseChains.promise f.stages.length) with
    | some (.fulfilled v) => outcome (.ok v)
    | some (.rejected e) => outcome (.error e)
    | _ => none
  let jobs := String.intercalate "/" ((← report.seen.mapM dispatchId).map toString)
  let handlers := String.intercalate "/" ((← report.last.events.mapM argumentLog).flatten.map toString)
  return s!"{result} {f.judge x} {report.seen.length} {jobs} [{handlers}]"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some row := describe f x | throw (IO.userError ("unrecognized observation " ++ stem))
      IO.println s!"{i} {x} {row}"

end PromiseAdoptionCases

def main (args : List String) : IO Unit := PromiseAdoptionCases.cases args
