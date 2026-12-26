import JsxContracts

namespace JsxContractCases
open ECMA.JSX.Contracts

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def text (s : List Nat) := String.ofList (s.map Char.ofNat)

private def call : ECMA.JSX.Step → Option String
  | .component fn input output =>
    some ("call:" ++ text fn.name ++ "(" ++ toString input ++ ")=" ++ toString output)
  | _ => none

private def verdict : Option Witness → String
  | none => "proved"
  | some w => String.intercalate "," (text w.name :: w.inputs.map toString ++
      [toString w.returned, toString w.wanted])

private def row (f : File) (j : Nat) (q : Task) (x : Int) : Option String := do
  let some run := f.invoke ECMA.JSX.attributes j x | none
  let some output := f.lowered.invoke ECMA.JSX.properties j x | none
  let .big answer := run.value | none
  _root_.guard (run == output && answer == q.answer f x)
  let some check := f.verdicts[j]? | none
  let wanted := q.wanted x
  let events := match q with
    | .component c => f.renderer.componentEvents ECMA.JSX.attributes c.fn x
    | .renderer .. => f.renderer.events ECMA.JSX.attributes x
  let lowered := match q with
    | .component c => f.lowered.renderer.componentEvents ECMA.JSX.properties c.fn x
    | .renderer .. => f.lowered.renderer.events ECMA.JSX.properties x
  _root_.guard (events == lowered && run.calls == events.filterMap ECMA.JSX.Step.called)
  let calls := events.filterMap call
  return String.intercalate " " [text q.name, toString x, toString answer, toString wanted,
    toString (answer == wanted), verdict check, String.intercalate "|" ("calls" :: calls)]

def runCases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".tsx"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for (q,j) in f.tasks.zipIdx do
      for x in samples do
        let some line := row f j q x | throw (IO.userError ("invalid execution " ++ stem))
        IO.println s!"{i} {line}"

end JsxContractCases

def main (files : List String) := JsxContractCases.runCases files
