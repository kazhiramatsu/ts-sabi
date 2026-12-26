import AsyncGeneratorConsumerLaws

namespace AsyncGeneratorConsumerCases
open ECMA.Objects ECMA.AsyncGenerators
open ECMA.AsyncGenerators.Consumer (File Visit)

private def inputs : List Int := [-340282366920938463463374607431768211457,-2,0,1,2,5,
  340282366920938463463374607431768211457]

-- Discover counts on the fixed test cases only. The full public
-- evaluator checks every count again, including idle queue conditions.
private def jobs (s : State) (q : ECMA.Generators.Request) :
    Option (Nat × State × ECMA.Promises.Outcome) := do
  let mut active ← Consumer.beginRequest s q
  for n in [:32] do
    if active.phase.queue.isEmpty then
      let (awake,out) ← Consumer.wake active
      return (n,awake,out)
    active ← step {} active
  none

private def counts (f : File) (x : Int) : Option (List Nat) := do
  let mut gen := Consumer.initial (lower x .undef f.producer.code)
  let mut trace := []
  let mut acc := f.init x
  for _ in [:32] do
    let (n,t,out) ← jobs gen (.next .undef)
    trace := trace ++ [n]
    match ← Consumer.inspect t.world.heap out with
    | .error _ | .ok none => return trace
    | .ok (some (.prim (.big value))) =>
      match (f.policy x).visit acc value with
      | .more a =>
        gen := t
        acc := a
      | .stop _ =>
        let (m,_,_) ← jobs t (.return .undef)
        return trace ++ [m]
    | _ => none
  none

private def row (f : File) (x : Int) (ns : List Nat) (t : State) : Option String := do
  _root_.guard (t.phase.queue.isEmpty && t.world.jobs.isEmpty && t.history.length == ns.length)
  _root_.guard (t.world.cells 0 == some (1,true))
  let result ← match t.world.promises 1 with
    | some (.fulfilled (.prim (.big value))) =>
      some ("=" ++ toString value ++ " " ++ toString (f.post.eval (f.args x value)))
    | some (.rejected (.thrown (.prim (.big value)))) => some ("!" ++ toString value ++ " false")
    | some (.rejected (.thrown (.prim .undef))) => some "!undefined false"
    | _ => none
  let ticks := ns.sum + ns.length
  return s!"{ticks} {result}"

def runCases (files : List String) : IO Unit := do
  for (file,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (file ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (file ++ ".js"))
    let some f := Consumer.readPair ts js | throw (IO.userError ("unsupported pair " ++ file))
    for x in inputs do
      let some ns := counts f x | throw (IO.userError ("incomplete schedule " ++ file))
      let some state := Consumer.runFile (some f) f.name x ns |
        throw (IO.userError ("unreplayable schedule " ++ file))
      let some result := row f x ns state | throw (IO.userError ("invalid settlement " ++ file))
      IO.println s!"{i} {x} {result}"

end AsyncGeneratorConsumerCases

def main (args : List String) : IO Unit := AsyncGeneratorConsumerCases.runCases args
