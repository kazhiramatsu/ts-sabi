import AsyncGeneratorYieldRead

namespace AsyncGeneratorYieldCases
open ECMA.Objects ECMA.AsyncGenerators
open ECMA.Generators (Request)
open ECMA.AsyncGenerators.Yields (File)

private def value : Val → String
  | .prim .undef => "_"
  | .prim (.big n) => toString n
  | .prim (.sym 3) => "symbol"
  | .prim .null => "null"
  | _ => "unexpected"

-- Inspect each request's own settled promise and iterator result.
private def describe (f : File) (x : Int) (t : State) (r : Response) : Option String := do
  let some (_,true) := t.world.cells r.entry.pair.cell | none
  match t.world.promises r.entry.pair.promise with
  | some (.fulfilled (.ref p)) =>
    _root_.guard (p == r.entry.resultRef)
    let o := t.world.heap p
    _root_.guard (o.ownKeys == [valueKey,doneKey])
    let some ⟨.data v true,true,true⟩ := o.own valueKey | none
    let some ⟨.data (.prim (.bool done)) true,true,true⟩ := o.own doneKey | none
    if done then return "=" ++ value v
    let .prim (.big n) := v | none
    return "+" ++ toString n ++ ":" ++ toString (f.post.eval (f.args x n))
  | some (.rejected (.thrown v)) => return "!" ++ value v
  | _ => none

private def sequences : Nat → List String
  | 0 => [""]
  | n+1 => (sequences n).flatMap fun calls => ["N","R","T"].map (calls ++ ·)

private def request (kind : Char) (v : Val) : Request :=
  match kind with
  | 'N' => .next v
  | 'R' => .return v
  | _ => .throw v

private def args : List Val := [.big 99,.prim (.sym 3),.undef,.big (-9),.prim .null]
private def inputs : List Int := [-2,0,340282366920938463463374607431768211457]

structure Trace where
  state : State
  calls : List Ref := []
  times : List Nat := []
  tick : Nat := 0

private def push (trace : Trace) (t : State) (tick : Nat) (calls : List Ref) : Option Trace := do
  for pending in t.phase.queue do
    let some (.pending []) := t.world.promises pending.pair.promise | none
    let some (_,false) := t.world.cells pending.pair.cell | none
  _root_.guard (t.history.length + t.phase.queue.length == calls.length)
  return ⟨t,calls,trace.times ++ List.replicate (t.history.length - trace.times.length) tick,tick⟩

private def turn (trace : Trace) : Option Trace := do
  let s := trace.state
  let next ← if s.world.jobs.isEmpty then some s else step {} s
  push trace next (trace.tick+1) trace.calls

private def collect (f : File) (x : Int) (qs : List Request) (stagger : Bool) :
    Option Trace := do
  let mut trace : Trace := ⟨start (lower x .undef f.code) 1,[],[],0⟩
  for q in qs do
    if stagger && !trace.calls.isEmpty then trace ← turn trace
    let (p,t) ← send {} q trace.state
    _root_.guard (!trace.calls.contains p)
    trace ← push trace t trace.tick (trace.calls ++ [p])
  -- A bound for the fixed fixtures, checked explicitly for exhaustion.
  for _ in [:32] do
    if trace.state.world.jobs.isEmpty then break
    trace ← turn trace
  _root_.guard (trace.state.world.jobs.isEmpty && trace.state.phase.queue.isEmpty &&
    trace.times.length == qs.length && trace.state.history.length == qs.length)
  return trace

private def row (f : File) (x : Int) (qs : List Request) (stagger : Bool) :
    Option String := do
  let trace ← collect f x qs stagger
  let replies ← (trace.state.history.zip trace.times).mapM fun (r,tick) => do
    let index := trace.calls.idxOf r.entry.pair.promise
    return s!"{index}@{tick}" ++ (← describe f x trace.state r)
  return String.intercalate "," replies

def runCases (files : List String) : IO Unit := do
  let histories := sequences 5
  for (file,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (file ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (file ++ ".js"))
    let some f := Yields.readPair ts js | throw (IO.userError ("unsupported source pair " ++ file))
    for x in inputs do
      let base := s!"{i} {x} "
      let some full := collect f x (ECMA.Generators.Yields.canonical (f.output x)) false
        | throw (IO.userError "canonical run failed")
      let .completed := full.state.phase | throw (IO.userError "canonical run did not finish")
      let some outputs := full.state.history.mapM (describe f x full.state)
        | throw (IO.userError "invalid result")
      IO.println (base ++ "canonical " ++ toString (f.judge x) ++ " " ++ String.intercalate "," outputs)
      for stagger in [false,true] do
        for label in histories do
          let qs := List.zipWith request label.toList args
          let some result := row f x qs stagger | throw (IO.userError ("invalid schedule " ++ label))
          IO.println (base ++ (if stagger then "stagger " else "queue ") ++ label ++ " " ++ result)

end AsyncGeneratorYieldCases

def main (args : List String) : IO Unit := AsyncGeneratorYieldCases.runCases args
