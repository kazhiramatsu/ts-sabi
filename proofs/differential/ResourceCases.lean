import ResourceLaws

namespace ResourceCases
open ECMA.Resources
open ECMA.Objects (Val Ref Heap)
open ECMA.Promises (PromiseEvent)

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def reason (h : Heap) : Nat → Val → Option String
  | _,.prim (.big n) => some (toString n)
  | fuel+1,.ref p => do
    _root_.guard ((h p).proto == some objectPrototype)
    let some ⟨.data (.prim (.big head)) true,false,true⟩ := (h p).own errorKey | none
    let some ⟨.data rest true,false,true⟩ := (h p).own suppressedKey | none
    return s!"S({head},{← reason h fuel rest})"
  | _,_ => none

-- Each internally settled promise is followed by its resume job.
-- The final root settlement is observed independently below.
private def trace (count : Nat) : List PromiseEvent → Nat → List String → Option (Nat × List String)
  | [.settle 1 _],ticks,seen => some (ticks,seen.reverse)
  | .settle p _ :: tail,ticks,seen => do
    _root_.guard (p ≥ receiver count)
    trace count tail (ticks+1) seen
  | .object (.call fn (.ref p) []) :: tail,ticks,seen => do
    let index := (p-4)/2
    _root_.guard (index < count && p == receiver index && fn == method index)
    trace count tail ticks (s!"{index}@{ticks}" :: seen)
  | _,_,_ => none

private def describe (f : File) (x : Int) : Option String := do
  let t ← runFile (some f) f.name x {}
  _root_.guard t.jobs.isEmpty
  let count := f.program.decls.length
  let (ticks,seen) ← trace count t.events 0 []
  _root_.guard (ticks == (jobs (f.program.observation x).first (f.program.cleanup x).events).length)
  let result ← match t.promises 1 with
    | some (.fulfilled (.prim (.big n))) => some s!"ok({n})"
    | some (.rejected (.thrown v)) => do
      let rejection ← reason t.heap (count+1) v
      pure s!"throw({rejection})"
    | _ => none
  let order := if seen.isEmpty then "-" else String.intercalate "/" seen
  return s!"{result} {f.judge x} {ticks} {order}"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some row := describe f x | throw (IO.userError ("unrecognized observation " ++ stem))
      IO.println s!"{i} {x} {row}"

end ResourceCases

def main (args : List String) : IO Unit := ResourceCases.cases args
