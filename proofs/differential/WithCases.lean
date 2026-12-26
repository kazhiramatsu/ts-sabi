import WithRead

namespace WithCases
open ECMA.Objects.WithEnv

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-7,-1,0,1,4,9,340282366920938463463374607431768211457]

private def showOpt : Option Int → String
  | none => "undefined"
  | some n => toString n

private def observe (f : File) (x : Int) : Option String := do
  let some out := f.invoke x (fun _ => {}) | none
  let .ok result := out.result | none
  let s := f.final x
  let some field := lookup out.heap | none
  let .ok property := field.result | none
  _root_.guard (property.same ((s.field.map ECMA.Objects.Val.big).getD .undef) &&
    result == f.answer x && out.events.length == ((f.initial x).events f.updates).length)
  return String.intercalate " " [toString x,toString result,toString (result == f.wanted x),
    toString s.lexical,showOpt s.field,toString s.own.isSome,showOpt s.parent]

def run (paths : List String) : IO Unit := do
  for path in paths do
    let text := Source.letters (← IO.FS.readFile path)
    let some f := readScript text | throw (IO.userError s!"unsupported script {path}")
    for x in samples do
      let some line := observe f x | throw (IO.userError s!"execution failed {path}")
      IO.println line

end WithCases

def main (paths : List String) := WithCases.run paths
