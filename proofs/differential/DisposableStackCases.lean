import DisposableStackContract

namespace DisposableStackCases
open ECMA.DisposableStacks
open ECMA.AsyncIteration.Model (Report logKey)
open ECMA.Objects (Event)
open ECMA.Promises (Status)

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def event : Event → Option String
  | .call 32 (.ref 31) [] => some "dispose"
  | .call 8 (.prim .undef) [] => some "defer"
  | .call 7 (.prim .undef) [.prim (.big v)] => some s!"adopt({v})"
  | .call 5 (.ref 4) [] => some "use"
  | .define 16 key (.prim (.big n)) => do
    _root_.guard (key == logKey)
    pure s!"log({n})"
  | _ => none

private def snapshot (initial : Int) (report : Report) : Option String := do
  let events ← report.events.mapM event
  let n ← report.log
  let phase ← match report.status,report.jobs with
    | some (.pending []),[.reaction (.resume _) _] => some "P"
    | some (.fulfilled _),[] | some (.rejected _),[] => some "S"
    | _,_ => none
  let writes := report.events.filterMap fun
    | .define 16 _ (.prim (.big v)) => some v
    | _ => none
  _root_.guard (writes.getLast?.getD initial == n)
  return phase ++ ":" ++ String.intercalate "/" events

private def status : Status → Option String
  | .fulfilled (.prim (.big n)) => some s!"ok({n})"
  | .rejected (.thrown (.prim (.big n))) => some s!"throw({n})"
  | _ => none

private def errors (f : File) (x : Int) : Option String := do
  let (_,t) ← Model.execute f.program x f.program.turns
  let heap := t.world.heap
  let obj := heap 6
  if obj.proto.isNone then return "-"
  _root_.guard (ECMA.Resources.instanceRef heap (.ref 6) == some 6)
  let some ⟨.data (.prim (.big current)) true,false,true⟩ := obj.own ECMA.Resources.errorKey | none
  let some ⟨.data (.prim (.big previous)) true,false,true⟩ := obj.own ECMA.Resources.suppressedKey | none
  return s!"{current}/{previous}"

private def describe (f : File) (x : Int) : Option String := do
  let turns := f.program.turns
  let states ← (List.range (turns + 1)).mapM (runFile (some f) f.name x)
  let last ← states.getLast?
  _root_.guard (last.ticks == turns)
  let result ← status (← last.status)
  let trace := String.intercalate "|" (← states.mapM (snapshot (f.program.before x)))
  return s!"{result} {f.judge x} {turns} {trace} {← errors f x}"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some row := describe f x | throw (IO.userError ("unrecognized observation " ++ stem))
      IO.println s!"{i} {x} {row}"

end DisposableStackCases

def main (args : List String) : IO Unit := DisposableStackCases.cases args
