import ThenableLaws

namespace ThenableCases
open ECMA.Thenables
open ECMA.Objects (Val)
open ECMA.Promises (PromiseEvent Outcome)

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def outcome : Outcome → Option String
  | .ok (.prim (.big n)) => some s!"ok({n})"
  | .error (.thrown (.prim (.big n))) => some s!"throw({n})"
  | _ => none

private def event (p : Program) : PromiseEvent → Option String
  | .getThen id => do
    _root_.guard (id == Model.receiver p)
    pure "Get"
  | .object (.call 11 (.ref 8) [.ref 7,key,.ref 9]) => do
    _root_.guard (key.same ECMA.Promises.thenKey.value)
    pure "Trap"
  | .object (.call 10 (.ref id) []) => do
    _root_.guard (id == Model.receiver p)
    pure "Getter"
  | .object (.call 16 (.prim .undef) [.prim (.big n)]) => some s!"resolve({n})"
  | .object (.call 17 (.prim .undef) [.prim (.big n)]) => some s!"reject({n})"
  | .object (.define 14 key (.prim (.big n))) => do
    _root_.guard (key == Model.logKey)
    pure s!"log({n})"
  | .callThen obj 12 pair => do
    _root_.guard (obj == Model.receiver p && pair == Model.callbackPair)
    pure "Then"
  | .object (.call 15 (.ref id) []) => do
    -- Internal lexical write adapter. Its assignment event follows.
    _root_.guard (id == Model.receiver p)
    pure ""
  | .settle 1 out => (outcome out).map ("first-" ++ ·)
  | .handler 13 out => (outcome out).map ("handler-" ++ ·)
  | .settle 2 out => (outcome out).map ("last-" ++ ·)
  | _ => none

private def describe (f : File) (x : Int) : Option String := do
  let (seen,t) ← runFile (some f) f.name x
  _root_.guard t.jobs.isEmpty
  let result ← match t.promises 2 with
    | some (.fulfilled v) => outcome (.ok v)
    | some (.rejected e) => outcome (.error e)
    | _ => none
  let log ← Model.log t.heap
  _root_.guard (log == f.program.finalLog x)
  let rows ← t.events.mapM (event f.program)
  let trace := String.intercalate "/" (rows.filter (fun value => !value.isEmpty))
  return s!"{result} {f.judge x} {seen.length} {trace}"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some row := describe f x | throw (IO.userError ("unrecognized observation " ++ stem))
      IO.println s!"{i} {x} {row}"

end ThenableCases

def main (args : List String) : IO Unit := ThenableCases.cases args
