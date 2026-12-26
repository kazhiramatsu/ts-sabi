import EcmaPureTextContract
import EcmaPureTextIndexBox

namespace PureIndexCases
open ECMA Primitive ECMA.Purity.Text

private def texts : List JSText.Units :=
  [[], [65], [65,66], [0], [0x65,0x301], [0xd834,0xdd1e], [0xd800], [0xdc00],
   [0xd83d,0xdc69,0x200d,0xd83d,0xdcbb]]

private def numbers : List Value :=
  [.num (.ord 0), .num .negZero, .num (.fromBig 1), .num (.fromBig (-1)),
   .num (.ord 0x3fe0000000000000), .num .nan, .num (.ord 0x7ff0000000000000),
   .num (.fromBig 4294967295)]

private structure World where
  receiver : Value
  index : Value
  throwing : Bool
  calls : Nat := 0
  correct : Bool := true

-- Observe both the receiver and the actual key at the lookup. A second
-- read can return a different string even on an unchanged receiver.
private def getter : Purity.Host World
  | .args _ (.prim .textIndex) [i,x] [] k, w =>
    let correct := w.correct && Intrinsic.same x w.receiver && Intrinsic.same i w.index
    let next := if w.throwing then State.thrown .typeError
                else State.ret (.str [if w.calls == 0 then 33 else 63]) k
    (some next,{ w with calls := w.calls + 1, correct })
  | _, w => (none,{w with correct := false})

private def render : Completion → Option String
  | .ok (.str [u]) => some s!"unit{u.toNat}"
  | .ok (.str []) => some "empty"
  | .ok .undef => some "undefined"
  | .ok (.bool b) => some (toString b)
  | .error .typeError => some "TypeError"
  | _ => none

private def observe (p : Program) (f : Proc) (x : Value) (throwing : Bool)
    (i : Value := .num (.ord 0)) : IO Unit := do
  let args := [x,i]
  let (.done c,w,events) := execute p getter 128 (start f args) {receiver := x,index := i,throwing}
    | throw (IO.userError "Unexpected access")
  let some result := render c | throw (IO.userError "Unsupported result")
  let approved := (ECMA.Purity.Text.eval p 4 f args).isSome
  unless w.correct && events.length == w.calls && approved == events.isEmpty do
    throw (IO.userError "Wrong receiver, key, trace or access check")
  IO.println s!"{result} {w.calls} {w.correct} {approved}"

private def shape (s : JSText.Units) (i : Nat) : IO Unit := do
  match (IndexBox.projected s none).own (.index i) with
  | none => IO.println "absent"
  | some ⟨.data (.prim (.str [u])) w,e,c⟩ => IO.println s!"own {u.toNat} {w} {e} {c}"
  | _ => throw (IO.userError "Wrong own descriptor")

def runAll (js : String) : IO Unit := do
  let some p := ECMA.read (Source.letters js) | throw (IO.userError "Unsupported JavaScript")
  let [direct,weak,guarded,twice,optional] := p | throw (IO.userError "Unexpected program")
  unless decide (Approved p) && decide (Scoped p) do
    throw (IO.userError "Unsupported ambient operation")
  for s in texts do
    for i in [:3] do shape s i
    for throwing in [false,true] do
      for key in numbers do
        observe p direct (.str s) throwing key
        observe p weak (.str s) throwing key
      for key in [Value.big 0,.big 1,.big (-1),.str [45,48]] do
        observe p direct (.str s) throwing key
      for f in [guarded,twice,optional] do observe p f (.str s) throwing
  observe p guarded .null false
  observe p guarded (.num (.fromBig 7)) false
  observe p optional .null false

end PureIndexCases

def main : IO Unit := do
  PureIndexCases.runAll (← (← IO.getStdin).readToEnd)
