import AsyncArrayCustomClose
import AsyncArrayFindRead

namespace AsyncArrayFindCases
open ECMA.AsyncArrayFind
open ECMA.AsyncArrayFind.Custom (Kind)
open ECMA.AsyncArrayFold (cursorCalls)
open ECMA.Objects (Ref)

private def kinds : List (String × Kind) :=
  [("absent",.absent),("missing",.missing),("success",.success),("unfinished",.unfinished),
   ("getThrows",.getThrows),("nonCallable",.nonCallable),("callThrows",.callThrows),
   ("primitive",.primitive),("doneThrows",.doneThrows),("valueThrows",.valueThrows),
   ("valueRejects",.valueRejects)]

private def large : Int := 340282366920938463463374607431768211457
private def samples : List (List Int) :=
  [[],[0],[1],[0,1],[2,-3,7],[0,0,0,-5],[-large,0,large],[-4,-2,-1,0,1,2,4,5,7,9]]

private def event : Ref × Ref → Option String
  | (20,10) => some "A"
  | (21,11) => some "N"
  | (22,11) => some "G"
  | (23,11) => some "R"
  | (25,24) => some "D"
  | (26,24) => some "V"
  | _ => none

private def snapshot (p : Ref) (s : ECMA.AsyncFunctions.State) : Option String := do
  let phase ← match s.world.promises p,s.world.jobs with
    | some (.pending []),[.reaction (.resume _) _] => some "P"
    | some (.fulfilled _),[] | some (.rejected _),[] => some "S"
    | _,_ => none
  return phase ++ ":" ++ String.join (← (cursorCalls s).mapM event)

private def describe (f : File) (xs : List Int) (c : Int) (kind : Kind) : Option String := do
  let test := f.test c
  let count := 2 * pulls xs test + closes xs test * Custom.extraJobs kind
  let (p,started) ← Custom.run xs kind f.mode test (f.initial c) 0
  let mut state := started
  let mut trace := [← snapshot p started]
  for _ in [:count] do
    let (next,none) ← ECMA.AsyncFunctions.step (Custom.config xs kind).host state | none
    state := next
    trace := (← snapshot p state) :: trace
  _root_.guard (state.nextTag == count)
  let result ← match state.world.promises p with
    | some (.fulfilled (.prim (.big y))) => do
      let .ok ok := (f.post xs c y).execute | none
      _root_.guard (f.judge xs c == ok)
      pure s!"ok({y}) {ok}"
    | some (.rejected (.thrown (.prim (.big e)))) => some s!"throw({e}) -"
    | some (.rejected (.error .typeError)) => some "TypeError -"
    | _ => none
  if kind == .absent then
    let (q,finalState) ← execute xs f.mode test (f.initial c) (turns xs test)
    let some (.fulfilled (.prim (.big z))) := finalState.world.promises q | none
    _root_.guard (z == f.returned xs c && cursorCalls finalState == cursorCalls state &&
      count == turns xs test && closeCount xs.length finalState == closes xs test)
  return s!"{result} {count} {String.intercalate "|" trace.reverse}"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for (xs,j) in samples.zipIdx do
      for c in (if f.capture.isSome then [-large,0,5,large] else [0]) do
        for (name,kind) in kinds do
          let some row := describe f xs c kind | throw (IO.userError ("invalid trace " ++ stem ++ name))
          IO.println s!"program-{i}-sample-{j}-capture-{c}-{name} {row}"

end AsyncArrayFindCases

def main (args : List String) : IO Unit := AsyncArrayFindCases.cases args
