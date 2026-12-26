import BlockSpec

namespace BlockCases
open ECMA.Blocks

private def errorName : ECMA.Error → String
  | .typeError => "TypeError"
  | .rangeError => "RangeError"
  | .referenceError => "ReferenceError"

private def line (o : Observation) : String :=
  let result := match o.exit with
    | .normal => "undefined"
    | .raised n => "!" ++ toString n
    | .returned n => "=" ++ toString n
    | .fault e => errorName e
  let tested := match o.verdict with
    | .unexpected => "unexpected"
    | .checked ok => toString ok
    | .failed e => errorName e
  result ++ " " ++ tested

private def values : List Int :=
  [-340282366920938463463374607431768211457,-3,-2,-1,0,1,2,3,340282366920938463463374607431768211457]

def examples (paths : List String) : IO Unit := do
  for (path,i) in paths.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (path ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (path ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unrecognized source pair " ++ path))
    let inputs := if f.params.length == 1 then values.map (fun x => [x])
      else values.flatMap (fun x => values.map (fun y => [x,y]))
    for xs in inputs do
      let some actual := runFile (readJS js) f.name xs | throw (IO.userError "failed JS run")
      let some o := f.observe xs | throw (IO.userError "missing observation")
      if actual.exit != o.exit then throw (IO.userError "observed a different completion")
      let arguments := String.intercalate "," (xs.map toString)
      IO.println s!"{i} [{arguments}] {line o}"

end BlockCases

def main (args : List String) : IO Unit := BlockCases.examples args
