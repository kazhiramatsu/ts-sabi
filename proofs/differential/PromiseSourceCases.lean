import PromiseRead

namespace PromiseSourceCases
open ECMA.Objects ECMA.PromiseChains

private def inputs : List Int :=
  [-340282366920938463463374607431768211457, -5, 0, 1, 17, 340282366920938463463374607431768211457]

private def describe : ECMA.Promises.Status → String
  | .fulfilled (.prim (.big n)) => "fulfilled " ++ toString n
  | .rejected (.thrown (.prim (.big n))) => "rejected " ++ toString n
  | _ => "unexpected"

-- Replay the individual jobs. The checkpoint goes behind the current
-- queue, so jobs they append will run in the following round.
private def timeline (env : ECMA.Effect.Store) (links : List Link) :
    List Stage → World → Option (List World)
  | [], _ => some []
  | .action _ :: rest, s => do
    let t ← one (host env links) s
    return t :: (← timeline env links rest t)
  | .cleanup c :: rest, s => do
    let turns ← cleanupTurns s (c.eval env)
    return turns.previous ++ [turns.last] ++ (← timeline env links rest turns.last)

private def rounds : Nat → List World → Nat
  | _, [] => 0
  | n, s :: states =>
    if n ≤ 1 then 1 + rounds s.jobs.length states else rounds (n-1) states

private def checkpoints (f : File) (x : Int) : Option Nat := do
  let env := f.locals x
  let links := f.links.map Stage.link
  let s ← start env (f.first.eval env) links
  return rounds s.jobs.length (← timeline env links f.links s)

def runCases (files : List String) : IO Unit := do
  for (file, i) in files.zipIdx do
    let source := Source.letters (← IO.FS.readFile (file ++ ".ts"))
    let target := Source.letters (← IO.FS.readFile (file ++ ".js"))
    let some f := readPair source target
      | throw (IO.userError ("unsupported promise chain or emission mismatch in " ++ file))
    for x in inputs do
      let some (p, world) := runFile (readJS target) f.name x
        | throw (IO.userError "failed to execute promise chain")
      unless world.jobs.isEmpty do throw (IO.userError "unexpected remaining jobs")
      let some status := world.promises p | throw (IO.userError "missing result promise")
      let some ticks := checkpoints f x | throw (IO.userError "missing FIFO checkpoints")
      IO.println (toString i ++ " " ++ toString x ++ " " ++ describe status ++ " " ++
        toString (f.judge x) ++ " " ++ toString ticks)

end PromiseSourceCases

def main (args : List String) : IO Unit := PromiseSourceCases.runCases args
