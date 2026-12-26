import PromiseDeferredContract

namespace PromiseDeferredCases
open ECMA.Promises.Deferred

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def side : ECMA.Promises.Job → Option String
  | .reaction (.resume 0) _ => some "L"
  | .reaction (.resume 1) _ => some "R"
  | _ => none

private def settlement : ECMA.Promises.PromiseEvent → Option String
  | .settle 1 _ => some "L"
  | .settle 2 _ => some "R"
  | _ => none

private def orderText (sides : List String) :=
  if sides.isEmpty then "-" else String.join sides

private def reply : Reply → String
  | .fulfilled x => s!"F({x})"
  | .rejected e => s!"R({e})"

private def result : Answer → String
  | .pending => "pending"
  | .winner x => s!"winner({x})"
  | .rejection e => s!"reject({e})"
  | .values a b => s!"values({a},{b})"
  | .aggregate a b => s!"errors({a},{b})"
  | .snapshots x y => s!"snapshots({reply x},{reply y})"

private def describe (f : File) (x : Int) : Option String := do
  let run ← mixedRegistration f.method (f.early x) (f.late x)
  let step := mixedCheckpoint f.method (f.early x) (f.late x)
  let events ← run.state.events.mapM settlement
  let order ← run.state.jobs.mapM side
  let jobs := order.length
  let phases ← (List.range (jobs+1)).mapM fun n => do
    let (answer,remaining,len) ← step n
    _root_.guard (remaining == jobs-n && len == answer.length)
    return if answer == .pending then "P" else "S"
  let (answer,0,_) ← step jobs | none
  _root_.guard (answer == f.output x && jobs == f.jobs x && (step (jobs+1)).isNone)
  return orderText events ++ " " ++ orderText order ++ " " ++
    String.join phases ++ " " ++ result answer ++ " " ++ toString (f.judge x)

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some row := describe f x | throw (IO.userError ("invalid checkpoint " ++ stem))
      IO.println s!"{i} {x} {row}"

end PromiseDeferredCases

def main (args : List String) : IO Unit := PromiseDeferredCases.cases args
