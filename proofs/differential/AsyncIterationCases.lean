import AsyncIterationLaws

namespace AsyncIterationCases
open ECMA.AsyncIteration
open ECMA.Objects (Event)
open ECMA.Promises (Status)

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def event : Event → Option String
  | .call 20 (.ref 10) [] => some "acquire"
  | .call 21 (.ref 11) [] => some "next"
  | .call 22 (.ref 11) [] => some "return"
  | .define 16 key (.prim (.big n)) => do
    _root_.guard (key == Model.logKey)
    pure s!"log({n})"
  | _ => none

private def snapshot (report : Model.Report) : Option String := do
  let events ← report.events.mapM event
  let n ← report.log
  let phase ← match report.status,report.jobs with
    | some (.pending []),[.reaction (.resume _) _] => some "P"
    | some (.fulfilled _),[] | some (.rejected _),[] => some "S"
    | _,_ => none
  _root_.guard (events.getLast? == some s!"log({n})")
  return phase ++ ":" ++ String.intercalate "/" events

private def status : Status → Option String
  | .fulfilled (.prim (.big n)) => some s!"ok({n})"
  | .rejected (.thrown (.prim (.big n))) => some s!"throw({n})"
  | _ => none

private def describe (f : File) (x : Int) : Option String := do
  let turns := f.program.turns
  let states ← (List.range (turns + 1)).mapM (runFile (some f) f.name x)
  let last ← states.getLast?
  _root_.guard (last.ticks == turns)
  let result ← status (← last.status)
  let trace := String.intercalate "|" (← states.mapM snapshot)
  return s!"{result} {f.judge x} {turns} {trace}"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some row := describe f x | throw (IO.userError ("unrecognized observation " ++ stem))
      IO.println s!"{i} {x} {row}"

end AsyncIterationCases

def main (args : List String) : IO Unit := AsyncIterationCases.cases args
