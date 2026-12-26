import JsxContracts

namespace JsxContractsTests
open ECMA.JSX.Contracts
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private def component (typed : Bool) (name impl rhs : String) : String :=
  let sig := if typed then "(p: {value: bigint}): bigint" else "(p)"
  let spec := if typed then "(v: {value: bigint}, result: bigint): boolean" else "(v,result)"
  "function " ++ name ++ sig ++ "{return " ++ impl ++ ";}" ++
    "function " ++ name ++ "_ensures" ++ spec ++ "{return result===" ++ rhs ++ ";}"

private def moduleText (typed : Bool) (score := "3n*v.value+2n") (shift := "v.value-5n")
    (render := "10n*x+13n") (unused := false) (missing := false) :=
  let sig := if typed then "(x: bigint): bigint" else "(x)"
  let spec := if typed then "(x: bigint, result: bigint): boolean" else "(x,result)"
  let tree := if unused then
    if typed then "<UI.Score value={x}/>" else "h(UI.Score,{value:x})"
    else if typed then "<Shift value={x}><UI.Score value={x+1n}/><Score value={2n}/></Shift>"
    else "h(Shift,{value:x},h(UI.Score,{value:x+1n}),h(Score,{value:2n}))"
  letters (ECMA.JSX.Reader.prelude typed true true "2n" "1n" ++ "\n" ++
    component typed "Score" "p.value*3n+2n" score ++
    (if missing then "function Shift(p:{value:bigint}): bigint {return p.value-5n;}"
      else component typed "Shift" "p.value-5n" shift) ++ "const UI={Score};" ++
    "export function render" ++ sig ++ "{return " ++ tree ++ ";}" ++
    "function render_ensures" ++ spec ++ "{return result===" ++ render ++ ";}")

private def ts := moduleText true
private def js := moduleText false
private def names := [letters "Score", letters "Shift", letters "render"]
private def report (f : File) := (f.names, f.verdicts)
private theorem accepted : (readPair ts js).map report = some (names, [none,none,none]) :=
  by decide +kernel
example : ProgramCorrect ts js := by
  obtain ⟨f,parsed,observed⟩ := Option.map_eq_some_iff.mp accepted
  apply (readPair_iff.mp parsed).allProved
  have verdicts : f.verdicts = [none,none,none] := congrArg Prod.snd observed
  rw [verdicts]
  rfl

-- Both the bad component and the renderer provide replayable evidence.
-- Shift still has a true postcondition and receives its own certificate.
private def broken (typed : Bool) := moduleText typed "4n*v.value+2n" (render := "10n*x+14n")
private def scoreBug : Witness := ⟨letters "Score",[1],5,6⟩
private def renderBug : Witness := ⟨letters "render",[0],13,14⟩
private def bad := readPair (broken true) (broken false)
private theorem found :
    bad.map report = some (names, [some scoreBug,none,some renderBug]) := by decide +kernel
private theorem parsed : bad.isSome = true := by simpa using congrArg Option.isSome found
private def file := bad.get parsed
private theorem pair : Corresponds (broken true) (broken false) file :=
  readPair_iff.mp (Option.some_get parsed).symm
private theorem failures : file.verdicts = [some scoreBug,none,some renderBug] := by
  have h := found
  rw [← Option.some_get parsed] at h
  exact congrArg Prod.snd (Option.some.inj h)

example : CounterexampleAt (broken true) (broken false) file 0 scoreBug :=
  pair.exposesAt (by rw [failures]; rfl)
example : ¬CorrectAt (broken true) (broken false) file 0 :=
  pair.refutedAt (w := scoreBug) (by rw [failures]; rfl)
example : CorrectAt (broken true) (broken false) file 1 :=
  pair.correctAt (by rw [failures]; rfl)
example : CounterexampleAt (broken true) (broken false) file 2 renderBug :=
  pair.exposesAt (by rw [failures]; rfl)
example : ¬ProgramCorrect (broken true) (broken false) :=
  pair.refutedProgram (i := 2) (w := renderBug) (by rw [failures]; rfl)

private def unused (typed : Bool) := moduleText typed (shift := "v.value-1n")
  (render := "3n*x+2n") (unused := true)
example : (readPair (unused true) (unused false)).map report =
    some (names, [none,some ⟨letters "Shift",[0],-5,-1⟩,none]) := by decide +kernel

private def edit (s : List Nat) (old next : String) :=
  letters ((String.ofList (s.map Char.ofNat)).replace old next)

-- The paired decoder cannot ignore a missing or changed contract.
example : readPair ts (moduleText false "4n*v.value+2n") = none := by decide +kernel
example : readTS (moduleText true (missing := true)) = none := by decide +kernel
#guard readTS (edit ts "Score_ensures" "Unknown_ensures") |>.isNone
#guard readTS (edit ts "3n*v.value" "3n*p.value") |>.isNone
#guard readTS (edit ts "3n*v.value" "3n*result") |>.isNone
#guard readTS (edit ts "10n*x+13n" "result") |>.isNone
#guard readTS (edit ts "10n*x+13n" "result+5n") |>.isNone
#guard readTS (edit ts "10n*x+13n" "10n*x+13n&&result>0n") |>.isNone
#guard readTS (edit ts "v: {value: bigint}" "v: bigint") |>.isNone
#guard readTS (edit ts "function Score_ensures" "export function Score_ensures") |>.isNone
#guard readTS (edit ts "function Score_ensures" (component true "Score" "p.value" "v.value" ++
  "function Score_ensures")) |>.isNone
#guard readJS (edit js "return result===3n" "return true;return result===3n") |>.isNone
#guard readPair ts (edit js "p.value*3n" "p.value*4n") |>.isNone
#guard readPair ts (edit js "UI.Score" "Score") |>.isNone
#guard (ECMA.JSX.readPair ts js).isNone
end JsxContractsTests
