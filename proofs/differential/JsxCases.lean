import JsxOrder

namespace JsxCases
open ECMA.JSX

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-2,0,1,3,5,340282366920938463463374607431768211457]

private def string (s : List Nat) := String.ofList (s.map Char.ofNat)

-- Print decimal code units so even a lone surrogate is observable.
private def units (s : Text.Units) := String.intercalate "." (s.map (fun u => toString u.toNat))

private def child : Child → String
  | .text s => "s(" ++ units s ++ ")"
  | .big v => "n(" ++ toString v ++ ")"

private def props (p : Writes) : String :=
  match p with
  | none => "null"
  | some _ =>
    let fields := Props.collect p
    let v := (fields.value.map (fun n => child (.big n))).getD "-"
    let lang := (fields.language.map (fun s => child (.text s))).getD "-"
    let active := (fields.active.map (fun b => "b(" ++ toString b ++ ")")).getD "-"
    "{" ++ v ++ "," ++ lang ++ "," ++ active ++ "}"

private def describe : Step → String
  | .write (.value v) => "value=" ++ child (.big v)
  | .write (.language s) => "xml:lang=" ++ child (.text s)
  | .write (.active b) => "active=b(" ++ toString b ++ ")"
  | .component fn input output =>
    "call:" ++ string fn.name ++ "(" ++ toString input ++ ")=" ++ toString output
  | .invoke c => string c.tag.string ++ props c.props ++ "[" ++
      String.intercalate "," (c.children.map child) ++ "]=" ++ toString c.result

private def row (f : File) (x : Int) : Option String := do
  let evaluated := f.execute x
  let events := f.root.events attributes x
  _root_.guard (events == f.lowered.root.events properties x &&
    evaluated == f.lowered.execute x && evaluated.calls == events.filterMap Step.called)
  let .big answer := evaluated.value | none
  _root_.guard (answer == (f.observe x).result)
  return toString answer ++ " " ++ toString (f.holds ⟨x,answer⟩) ++ " " ++
    String.intercalate "|" (events.map describe)

def runCases (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".tsx"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
    let some f := readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    for x in samples do
      let some line := row f x | throw (IO.userError ("invalid execution " ++ stem))
      IO.println s!"{i} {x} {line}"

end JsxCases

def main (files : List String) := JsxCases.runCases files
