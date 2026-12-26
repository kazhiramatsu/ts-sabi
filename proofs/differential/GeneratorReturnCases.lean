import GeneratorReturnLaws
import AsyncGeneratorReturnLaws

namespace GeneratorReturnCases
open ECMA.Objects ECMA.AsyncGenerators
open ECMA.Generators (Reply Request)
open ECMA.Generators.Returns (File)

private def inputs : List Int :=
  [-340282366920938463463374607431768211457,-2,0,1,5,340282366920938463463374607431768211457]

private def args (sent : Int) : List Val :=
  [.prim (.sym 17),.big sent,.big 91,.undef,.prim .null,.big (-18)]

private def render : Reply → Option String
  | .ok ⟨.prim (.big n),false⟩ => some ("+" ++ toString n)
  | .ok ⟨.prim (.big n),true⟩ => some ("=" ++ toString n)
  | .ok ⟨.prim .undef,true⟩ => some "_"
  | .error (.thrown (.prim (.big n))) => some ("!" ++ toString n)
  | _ => none

private def synchronous (f : File) (x sent : Int) : Option String := do
  let qs := (args sent).map Request.next
  let s ← ECMA.Generators.Returns.runFile (some f) f.name x (fun _ => {}) qs
  let .completed := s.state | none
  _root_.guard (s.replies.length == qs.length && s.events.isEmpty)
  let results ← s.replies.mapM render
  return String.intercalate "," results

-- Fetch each response from the settled promise, including the actual
-- fields of its iterator result. Observe the index and time of delivery.
private def delivered (t : State) (r : Response) : Option Reply := do
  let some (id,true) := t.world.cells r.entry.pair.cell | none
  _root_.guard (id == r.entry.pair.promise)
  match t.world.promises id with
  | some (.rejected e) => return .error e
  | some (.fulfilled (.ref p)) =>
    _root_.guard (p == r.entry.resultRef)
    let obj := t.world.heap p
    _root_.guard (obj.ownKeys == [valueKey,doneKey])
    let some ⟨.data value true,true,true⟩ := obj.own valueKey | none
    let some ⟨.data (.prim (.bool done)) true,true,true⟩ := obj.own doneKey | none
    return .ok ⟨value,done⟩
  | _ => none

private def queued (f : File) (x sent : Int) (stagger : Bool) : Option String := do
  let mut t := start (lower x .undef f.code) 1
  let mut calls := []
  let mut times := []
  let mut tick := 0
  let mut incoming := args sent
  -- A fixed-fixture bound, checked for exhaustion before returning.
  for _ in [:32] do
    let now := if stagger then incoming.take 1 else incoming
    incoming := incoming.drop now.length
    for a in now do
      let (id,next) ← send {} (.next a) t
      _root_.guard (!calls.contains id)
      calls := calls ++ [id]
      t := next
    for entry in t.phase.queue do
      let some (.pending []) := t.world.promises entry.pair.promise | none
      let some (_,false) := t.world.cells entry.pair.cell | none
    _root_.guard (t.history.length + t.phase.queue.length == calls.length)
    times := times ++ List.replicate (t.history.length - times.length) tick
    if incoming.isEmpty && t.world.jobs.isEmpty then break
    if !t.world.jobs.isEmpty then t ← step {} t
    tick := tick + 1
  let .completed := t.phase | none
  _root_.guard (incoming.isEmpty && t.world.jobs.isEmpty && times.length == calls.length &&
    t.history.length == calls.length)
  let replies ← (t.history.zip times).mapM fun (r,time) => do
    let actual ← render (← delivered t r)
    _root_.guard (actual == (← render r.reply))
    return s!"{calls.idxOf r.entry.pair.promise}@{time}{actual}"
  return String.intercalate "," replies

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let (isAsync,f) ← match ECMA.Generators.Returns.readPair ts js, Returns.readPair ts js with
      | some f,none => pure (false,f)
      | none,some f => pure (true,f)
      | _,_ => throw (IO.userError ("expected one valid pair " ++ stem))
    for x in inputs do
      for sent in inputs do
        let base := s!"{i} {x} {sent} {f.judge x sent} "
        if isAsync then
          for stagger in [false,true] do
            let some row := queued f x sent stagger | throw (IO.userError ("bad schedule " ++ base))
            IO.println (base ++ (if stagger then "stagger " else "queue ") ++ row)
        else
          let some row := synchronous f x sent | throw (IO.userError ("bad history " ++ base))
          IO.println (base ++ "sync " ++ row)

end GeneratorReturnCases

def main (args : List String) : IO Unit := GeneratorReturnCases.cases args
