import AsyncArrayFoldRead

namespace AsyncArrayFoldCases
open ECMA.AsyncArrayFold
open ECMA.Objects (Ref)
open ECMA.GeneratorDelegate (valueKey doneKey)

private def large : Int := 340282366920938463463374607431768211457
private def samples : List (List Int) :=
  [[],[0],[1],[-2],[1,1],[1,-2],[-3,0,4],[large,-large,3,large],
    [0,1,2,3,4,5,6,7,8,9,10,11,12]]

private def scales : List Int := [-large,-5,-2,0,1,3,5,large]

private def snapshot (p : Ref) (s : ECMA.AsyncFunctions.State) : Option String := do
  let count ← index s.world.heap
  _root_.guard (cursorCalls s == (20,10) :: List.replicate count (21,11))
  let phase ← match s.world.promises p,s.world.jobs with
    | some (.pending []),[.reaction (.resume _) _] => some "P"
    | some (.fulfilled _),[] => some "S"
    | _,_ => none
  let obj := s.world.heap (raw (count-1))
  let some ⟨.data (.prim (.bool done)) true,true,true⟩ := obj.own doneKey | none
  let some ⟨.data (.prim v) true,true,true⟩ := obj.own valueKey | none
  let item ← match done,v with
    | true,.undef => some "D"
    | false,.big x => some (toString x)
    | _,_ => none
  return s!"{phase}:{count}:{item}"

private def describe (f : File) (xs : List Int) (c : Int) : Option String := do
  let count := turns xs.length
  let (p,started) ← execute xs (f.step c) (f.initial c) 0
  let mut state := started
  let mut trace := [← snapshot p started]
  for _ in [:count] do
    let (next,none) ← ECMA.AsyncFunctions.step (config xs).host state | none
    state := next
    trace := (← snapshot p state) :: trace
  _root_.guard (state.nextTag == count)
  let some (.fulfilled (.prim (.big y))) := state.world.promises p | none
  let .ok ok := (f.post xs c y).execute | none
  _root_.guard (f.judge xs c == ok)
  return s!"{y} {ok} {count} {String.intercalate "|" trace.reverse}"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for (xs,j) in samples.zipIdx do
      for c in (if f.capture.isSome then scales else [0]) do
        let some row := describe f xs c | throw (IO.userError ("invalid trace " ++ stem))
        IO.println s!"{i} {j} {c} {row}"

end AsyncArrayFoldCases

def main (args : List String) : IO Unit := AsyncArrayFoldCases.cases args
