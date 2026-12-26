import AsyncContractLaws

namespace AsyncContractCases
open ECMA.Objects ECMA.AsyncFunctions.Contracts

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-2,0,5,340282366920938463463374607431768211457]

private def tuples : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => samples.flatMap fun first => (tuples n).map (first :: ·)

private def row (f : File) (xs : List Int) : Option String := do
  let n ← waits (f.code.lower (f.locals xs))
  for i in [:n] do
    let (id,t) ← runFile (some f) f.name xs {} i
    let some (.pending []) := t.world.promises id | none
    _root_.guard (t.world.jobs.length == 1)
  let (id,t) ← runFile (some f) f.name xs {} n
  _root_.guard (id == 1 && t.world.jobs.isEmpty && (runFile (some f) f.name xs {} (n+1)).isNone)
  let actual ← match t.world.promises id with
    | some (.fulfilled (.prim (.big value))) => some ("=" ++ toString value)
    | some (.rejected (.thrown (.prim (.big value)))) => some ("!" ++ toString value)
    | _ => none
  let projected ← match f.output xs with
    | .returned value => some ("=" ++ toString value)
    | .raised value => some ("!" ++ toString value)
    | .normal => none
  _root_.guard (actual == projected)
  return s!"{n} {actual} {f.judge xs}"

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("bad pair " ++ stem))
    for xs in tuples f.params.length do
      let label := "[" ++ String.intercalate "," (xs.map toString) ++ "]"
      let some result := row f xs | throw (IO.userError ("missing run " ++ stem ++ label))
      IO.println s!"{i} {label} {result}"

end AsyncContractCases

def main (args : List String) : IO Unit := AsyncContractCases.cases args
