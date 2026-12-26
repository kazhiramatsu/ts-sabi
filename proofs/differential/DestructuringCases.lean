import DestructureRead

/- Execute the exact modules produced by destructuring.mjs. For the two
   TypeScript fixtures also check that the entire source and emission
   have the same body, defaults and postcondition. -/
namespace DestructuringCases
open ECMA.Destructure

private def inputs : List Int :=
  ((List.range 257).map fun k => Int.ofNat k - 128) ++ [2 ^ 256 + 17, -(2 ^ 256 + 17)]

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let read ← if ← System.FilePath.pathExists (stem ++ ".ts") then do
      let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
      pure (readPair ts js)
    else pure (readJS js)
    let some f := read | throw (IO.userError ("unsupported destructuring in " ++ stem))
    for x in inputs do
      let some y := runFile read f.name x | throw (IO.userError ("no result in " ++ stem))
      unless y == f.output x do throw (IO.userError "compiled arithmetic and direct execution disagree")
      IO.println s!"{stem} {x} {y}"

end DestructuringCases

def main := DestructuringCases.run
