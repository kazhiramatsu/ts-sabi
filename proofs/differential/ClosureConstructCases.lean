import ClosureConstructLaws

namespace ClosureConstructCases
open ECMA.Objects ECMA.Closures.Construct

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def read (h : Heap) (p : Ref) : Option Int := do
  let some ⟨.data (.prim (.big n)) true,true,true⟩ := (h p).own Model.key | none
  return n

private def event (newTarget : String) : Event → Option String
  | .call 6 (.ref 2) [] => some "get"
  | .define 5 _ (.prim (.big n)) => some ("hits=" ++ toString n)
  | .call 1 (.ref 7) [.prim (.big n)] => some (newTarget ++ "(" ++ toString n ++ ")")
  | .define 7 _ (.prim (.big n)) => some ("value=" ++ toString n)
  | _ => none

private def describe (f : File) (x : Int) : Option String := do
  let out ← runFile (some f) f.name x
  let .ok (.prim (.big value)) := out.result | none
  _root_.guard (value == f.output x)
  let trace : String ← match f.program with
    | .build b => do
      _root_.guard ((out.heap Model.fresh).proto == some Model.proto)
      _root_.guard ((← read out.heap Model.ignored) == 0)
      let actual ← read out.heap Model.fresh
      let hits ← read out.heap Model.counter
      _root_.guard (actual + hits == value)
      let marker ← match (Model.plan b x).newTarget with
        | 1 => some "Box"
        | 2 => some "Bound"
        | _ => none
      let log ← out.events.mapM (event marker)
      pure (String.intercalate "/" log)
    | .arrow | .arrowTarget => do
      let target := f.program == .arrowTarget
      let some ⟨h,.error (.error .typeError),[]⟩ := Model.attempt x target (Model.arrowHeap x) | none
      _root_.guard ((← read h Model.counter) == 0 && out.events.isEmpty)
      pure "TypeError"
  return s!"{value} {f.judge x} {trace}"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some row := describe f x | throw (IO.userError ("unrecognized observation " ++ stem))
      IO.println s!"{i} {x} {row}"

end ClosureConstructCases

def main (args : List String) : IO Unit := ClosureConstructCases.cases args
