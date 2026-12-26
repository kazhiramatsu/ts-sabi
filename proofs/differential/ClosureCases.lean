import ClosureLaws

namespace ClosureCases
open ECMA.Objects ECMA.Closures

private def inputs : List Int :=
  [-340282366920938463463374607431768211457,-7,-2,0,1,2,5,340282366920938463463374607431768211457]

private def value : Val → Option String
  | .prim .undef => some "undefined"
  | .prim .null => some "null"
  | .prim (.big n) => some (toString n)
  | _ => none

private def logCall (entry : Call) : Option String := do
  let self ← value entry.receiver
  let args ← entry.args.mapM value
  return self ++ "(" ++ String.intercalate "," args ++ ")"

private def report (f : File) (x : Int) (s : Step) : Option String := do
  let result ← match s.2 with
    | .ok (.prim (.big n)) => some ("=" ++ toString n)
    | .error (.thrown (.prim (.big n))) => some ("!" ++ toString n)
    | _ => none
  let post ← f.judge x
  let trace ← s.1.trace.mapM logCall
  return result ++ " " ++ toString post ++ " " ++ String.intercalate "/" trace

def cases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in inputs do
      let some step := runFile (readJS js) f.name x | throw (IO.userError ("no execution " ++ stem))
      let some row := report f x step | throw (IO.userError ("unknown value " ++ stem))
      IO.println s!"{i} {x} {row}"

end ClosureCases

def main (args : List String) : IO Unit := ClosureCases.cases args
