import JsxContracts

namespace JsxBodyTests
open Source
open ECMA.JSX
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private def component (typed checks : Bool) (name tree rhs : String) :=
  let sig := if typed then "(p:{value:bigint}):bigint" else "(p)"
  let spec := if typed then "(p:{value:bigint},result:bigint):boolean" else "(p,result)"
  "function " ++ name ++ sig ++ "{return " ++ tree ++ ";}" ++
    (if checks then "function " ++ name ++ "_ensures" ++ spec ++ "{return result===" ++ rhs ++ ";}"
     else "")

private def declarations (typed checks : Bool) (offset := "1n") (tag := "badge") :=
  let score := if typed then
    "(<badge value={p.value}><small value={p.value+2n}/></badge>)"
    else "(h(\"" ++ tag ++ "\",{value:p.value},h(\"small\",{value:p.value+2n})))"
  let shift := if typed then
    "<row value={-p.value-2n}><Score value={p.value-" ++ offset ++ "}/></row>"
    else "h(\"row\",{value:-p.value-2n},h(Score,{value:p.value-" ++ offset ++ "}))"
  Reader.prelude typed true true "2n" "1n" ++ "\n" ++
    component typed checks "Score" score "3n*p.value+2n" ++
    component typed checks "Shift" shift "p.value-5n"

private def program (typed checks : Bool) (offset := "1n") (tag := "badge") :=
  let sig := if typed then "(x:bigint):bigint" else "(x)"
  let spec := if typed then "(x:bigint,result:bigint):boolean" else "(x,result)"
  let tree := if typed then "<Shift value={x}/>" else "h(Shift,{value:x})"
  letters (declarations typed checks offset tag ++
    "export function render" ++ sig ++ "{return " ++ tree ++ ";}" ++
    "function render_ensures" ++ spec ++ "{return result===x-5n;}")

private def ts := program true false
private def js := program false false
example : ProgramCorrect ts js := program_iff.mp (by decide +kernel)

-- A different intrinsic leaves these affine equations unchanged, but
-- the factory arguments and the two source trees must still agree.
example : readPair ts (program false false (tag := "other")) = none := by decide +kernel

private def trace : Step → Option (List Nat × Int × Int)
  | .component fn x y => some (fn.name,x,y)
  | _ => none

example : (readPair ts js).map (fun f => (f.events attributes 0).filterMap trace) =
    some [(letters "Score",-1,-1),(letters "Shift",0,-5)] := by decide +kernel

private def report (f : Contracts.File) := (f.names, f.verdicts)
private def names := [letters "Score",letters "Shift",letters "render"]

example : (Contracts.readPair (program true true) (program false true)).map report =
    some (names,[none,none,none]) := by decide +kernel

private def bad (typed : Bool) := program typed true "2n"
private def shiftBug : Contracts.Witness := ⟨letters "Shift",[0],-8,-5⟩
private def renderBug : Contracts.Witness := ⟨letters "render",[0],-8,-5⟩
private theorem failed : (Contracts.readPair (bad true) (bad false)).map report =
    some (names,[none,some shiftBug,some renderBug]) := by decide +kernel

example : ¬Contracts.ProgramCorrect (bad true) (bad false) := by
  obtain ⟨f,found,verdict⟩ := Option.map_eq_some_iff.mp failed
  have results : f.verdicts = [none,some shiftBug,some renderBug] := congrArg Prod.snd verdict
  exact (Contracts.readPair_iff.mp found).refutedProgram (i := 1) (w := shiftBug) (by rw [results]; rfl)

private def edit (s : List Nat) (old next : String) :=
  letters ((String.ofList (s.map Char.ofNat)).replace old next)

-- References in JSX bodies are statically bound. A later function,
-- recursive call, or a parameter shadowing that function is inadmissible.
#guard readTS (edit ts "<Score value" "<Shift value") |>.isNone
#guard readJS (edit js "h(Score," "h(Shift,") |>.isNone
#guard readTS (edit ts "<small" "<Shift") |>.isNone
#guard readTS (edit ts "p.value+2n" "p+2n") |>.isNone
#guard readTS (edit ts "p.value+2n" "p.other+2n") |>.isNone
#guard readTS (edit ts "return (" "return\n(") |>.isNone
#guard readTS (edit ts "return <row" "return\n<row") |>.isNone
#guard readJS (edit js "return (" "return\n(") |>.isNone
#guard readJS (edit js "return h(" "return\nh(") |>.isNone
#guard readPair ts (edit js "h(Score," "h(\"score\",") |>.isNone
#guard readPair ts (edit js "p.value+2n" "p.value+3n") |>.isNone
#guard readPair ts (edit js "p.value+2n" "p.value+2n+0n") |>.isNone
#guard readTS (edit ts "Shift(p:" "Shift(Score:") |>.isNone
#guard readJS (edit js "Shift(p)" "Shift(Score)") |>.isNone
#guard readTS (edit ts "</badge>);" "</badge>);throw 1n;") |>.isNone
#guard readTS (edit ts "</row>;" "</row>; extra();") |>.isNone
#guard readTS (edit ts "</row>;" "</row>") |>.isNone
#guard readJS (edit js "h(Score," "unknown(Score,") |>.isNone
#guard Contracts.readPair (program true true) (program false true (tag := "other")) |>.isNone

private def ui (typed : Bool) :=
  if typed then edit (edit ts "<Score value" "<UI.Score value")
    "export function" "const UI={Score}; export function"
  else edit (edit js "h(Score," "h(UI.Score,")
    "export function" "const UI={Score}; export function"

#guard check (ui true) (ui false)
#guard readTS (edit (ui true) "const UI={Score};" "") |>.isNone
#guard readTS (edit (ui true) "const UI={Score};" "const UI={Shift};") |>.isNone
#guard readJS (edit (ui false) "const UI={Score};" "const UI={Shift};") |>.isNone
#guard readPair (ui true) (edit (ui false) "h(UI.Score," "h(Score,") |>.isNone
#guard readTS (edit (ui true) "p.value-1n" "UI.value-1n") |>.isNone

private def weighted (typed : Bool) :=
  let base := if typed then ts else js
  edit (edit (edit base "a * 2n" "a * -3n") "x-5n" "x+10n") "const Fragment" "const  Fragment"
#guard check (weighted true) (weighted false)
#guard readPair (weighted true) js |>.isNone
#guard readTS (edit (weighted true) "a * -3n" "a * next()") |>.isNone
#guard readTS (edit (weighted true) "tag({ value: total })" "tag({ value: 0n })") |>.isNone

end JsxBodyTests
