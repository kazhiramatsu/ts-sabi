import ObjectClassRead

/- Execute each pair of actual source and emitted module texts from
   classes-read.mjs. Compare the externally observable result. The Lean
   side also checks both private fields of the receiver after the call. -/
namespace ClassReadCases
open ECMA.Objects ECMA.Objects.Classes

private def inputs : List Int :=
  [0, -1, 1, -3, 3, -(2^53 + 1), 2^53 + 1, -(2^100), 2^100, -(2^256 + 1), 2^256 + 1]

def run (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected module paths")
  for stem in args do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported class pair " ++ stem))
    unless f.name == Source.letters "adjust" do throw (IO.userError "expected adjust")
    for v in inputs do
      let some result := f.invoke v (fun _ => {}) | throw (IO.userError "unsupported class operation")
      let .ok (.prim (.big n)) := result.result | throw (IO.userError "bad accessor completion")
      let some (.field (.prim (.big lower))) := privateFind result.heap instanceRef baseBrand
        | throw (IO.userError "missing base field")
      let some (.field (.prim (.big shift))) := privateFind result.heap instanceRef childBrand
        | throw (IO.userError "missing derived field")
      unless lower == f.stored v && shift == f.shift do throw (IO.userError "wrong private slots")
      IO.println (stem ++ " " ++ toString v ++ " " ++ toString n)

end ClassReadCases

def main := ClassReadCases.run
