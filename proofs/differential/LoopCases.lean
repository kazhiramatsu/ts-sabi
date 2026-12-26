import LoopRead

/- The fixed control-flow fixtures from loops.mjs. Compare both normal
   bigint returns and the payloads of uncaught bigint exceptions. -/
namespace LoopCases
open ECMA.Loops

private def inputs : List Int :=
  (List.range 65).map fun k => Int.ofNat k - 32

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported loop pair " ++ stem))
    for x in inputs do
      let some out := runFor f.loop.step probeLimit (f.loop.enter x)
        | throw (IO.userError s!"no completion for {stem} {x}")
      match f.loop.resultOf out, out.flow with
      | some y, _ => IO.println s!"{stem} {x} return {y}"
      | none, .raised e => IO.println s!"{stem} {x} throw {e}"
      | _, _ => throw (IO.userError "unexpected control transfer")

end LoopCases

def main := LoopCases.run
