import AsyncChainRead

namespace AsyncChainCases
open ECMA.AsyncChains

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-1,0,1,17,340282366920938463463374607431768211457]

private def describe : ECMA.Promises.Status → Option String
  | .fulfilled (.prim (.big n)) => some ("fulfilled " ++ toString n)
  | .rejected (.thrown (.prim (.big n))) => some ("rejected " ++ toString n)
  | _ => none

-- A marker appended at the back of the FIFO must wait for every job
-- already there. Their children will run only after that marker.
private def rounds : Nat → List Nat → Option Nat
  | 0, [] => some 0
  | _+1, [] | _, 0 :: _ => none
  | 0, (n+1) :: rest => (rounds n rest).map (·+1)
  | k+1, (n+1) :: rest => if k ≤ n then rounds k rest else none

def runCases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some report := runFile (some f) f.name x | throw (IO.userError "execution failed")
      let w := report.final.world
      unless w.jobs.isEmpty do throw (IO.userError "leftover jobs")
      unless report.depths.length == steps (f.locals x) f.links f.control do
        throw (IO.userError "wrong job count")
      let some status := (w.promises report.target).bind describe
        | throw (IO.userError "missing result")
      let some ticks := rounds 0 report.depths | throw (IO.userError "inconsistent FIFO depths")
      IO.println s!"{i} {x} {status} {f.judge x} {ticks}"

end AsyncChainCases

def main (files : List String) : IO Unit := AsyncChainCases.runCases files
