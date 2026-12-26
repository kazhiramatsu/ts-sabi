import AsyncGeneratorQueueContract

namespace AsyncGeneratorQueueCases
open ECMA.AsyncGenerators (Observation step)
open ECMA.AsyncGenerators.Queued (File Answer readPair decode observations)

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def value : Option Int → String
  | some n => toString n
  | none => "undefined"

private def describe : Answer → String
  | .fulfilled false n => "Y(" ++ value n ++ ")"
  | .fulfilled true n => "D(" ++ value n ++ ")"
  | .rejected e => "R(" ++ value e ++ ")"

private def response : Option Observation → Option (Option Answer)
  | some (.settled r) => (decode r).map some
  | some .pending => some none
  | none => none

-- The finite fixture fails if it exceeds its job budget. The formal
-- totality theorem and all-input certificates require no job budget.
private def checkpoints (refs : List ECMA.Objects.Ref) :
    Nat → ECMA.AsyncGenerators.State → Option (List Nat × List Answer)
  | 0,_ => none
  | n+1,s => do
    _root_.guard (s.refs == refs)
    let seen ← (observations (fun _ _ _ => ECMA.Objects.unsupported) refs s).mapM response
    let settled := seen.filterMap id
    let count := settled.length
    _root_.guard (seen == settled.map some ++ List.replicate s.phase.queue.length none &&
      count == s.history.length)
    if s.world.jobs.isEmpty then
      _root_.guard s.phase.queue.isEmpty
      return ([count],settled)
    _root_.guard (s.world.jobs.length == 1)
    let (more,answers) ← checkpoints refs n (← step {} s)
    return (count :: more,answers)

private def row (f : File) (x : Int) : Option String := do
  let (refs,s) ← f.apply x
  _root_.guard (refs.eraseDups == refs && refs.length == f.calls.length)
  let (counts,answers) ← checkpoints refs 64 s
  _root_.guard (f.output x == some answers)
  return String.intercalate "," (counts.map toString) ++ " " ++
    String.intercalate "," (answers.map describe) ++ " " ++ toString (f.judge x)

def runCases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some line := row f x | throw (IO.userError ("invalid execution " ++ stem))
      IO.println s!"{i} {x} {line}"

end AsyncGeneratorQueueCases

def main (files : List String) : IO Unit := AsyncGeneratorQueueCases.runCases files
