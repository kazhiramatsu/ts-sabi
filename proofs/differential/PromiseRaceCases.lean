import PromiseDeferredDispatch

namespace PromiseRaceCases
open ECMA.Promises.Deferred.Entry (File readPair)
open ECMA.Promises.Deferred (environment history)
open ECMA.PromiseRace (run observe cost)

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def signal : ECMA.Promises.PromiseEvent → Option String
  | .settle 1 _ => some "L"
  | .settle 2 _ => some "R"
  | _ => none

private def reaction : ECMA.Promises.Job → Option String
  | .reaction (.resume 0) _ => some "L"
  | .reaction (.resume 1) _ => some "R"
  | _ => none

-- A marker behind n outstanding jobs sees them before the jobs they
-- append. Count those groups using the actual queue depths.
private def waves : Nat → List Nat → Option (List Nat)
  | 0, [] => some []
  | _+1, [] | _, 0 :: _ => none
  | 0, (n+1) :: rest => (waves n rest).map ((n+1) :: ·)
  | k+1, (n+1) :: rest => if k ≤ n then waves k rest else none

private def order (xs : List String) := if xs.isEmpty then "-" else String.join xs

private def row (f : File) (x : Int) : Option String := do
  let b := f.body
  _root_.guard (b.method == .race && !f.stages.isEmpty)
  let env := environment b.param x
  let r ← run env (b.early x) (b.late x) f.stages
  let world := r.final.world
  let input ← r.initial.state.events.mapM signal
  let queue ← r.initial.state.jobs.mapM reaction
  let checkpoints ← (List.range (queue.length+1)).mapM fun n => do
    let t ← ECMA.Promises.Combinators.Source.advance n r.initial
    let status ← t.state.promises ECMA.PromiseRace.arena.target
    let some (.pending _) := t.state.promises (ECMA.PromiseRace.target f.stages) | none
    return (t.state.jobs.length,match status with | .pending _ => "P" | _ => "S")
  let depths := (checkpoints.dropLast.map Prod.fst) ++ r.final.depths
  let counts ← waves 0 depths
  let answer ← observe f.stages world
  _root_.guard (world.jobs.isEmpty && counts.sum == r.jobs && answer == f.output x &&
    r.jobs == cost env (history (b.commands x)) f.stages)
  let text ← match answer with
    | .pending => some "pending"
    | .winner n => some s!"fulfilled({n})"
    | .rejection e => some s!"rejected({e})"
    | _ => none
  let sizes := if counts.isEmpty then "-" else String.intercalate "," (counts.map toString)
  return s!"{order input} {order queue} {String.join (checkpoints.map Prod.snd)} {r.jobs} {sizes} {text} {f.judge x}"

def runCases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some line := row f x | throw (IO.userError ("invalid execution " ++ stem))
      IO.println s!"{i} {x} {line}"

end PromiseRaceCases

def main (files : List String) : IO Unit := PromiseRaceCases.runCases files
