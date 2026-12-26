import EcmaPureTextBox
import EcmaPureTextContract

namespace PureTextCases
open ECMA Primitive
namespace Checked
open ECMA.Purity.Text

private def texts : List JSText.Units :=
  [[], [65], [0], [0x65,0x301], [0x65e5,0x672c,0x8a9e], [0xd834,0xdd1e],
   [0xd800], [0xdc00], [0xd83d,0xdc69,0x200d,0xd83d,0xdcbb]]

private def numbers : List JSNumber :=
  [.ord 0, .negZero, .fromBig 1, .fromBig (-1), .nan, .ord 0x7ff0000000000000]

private structure World where
  expected : Value
  isThrowing : Bool
  count : Nat := 0
  correct : Bool := true

private def getter : Purity.Host World
  | .args _ (.prim .length) [receiver] [] k, w =>
    let count := w.count + 1
    let next := if w.isThrowing then State.thrown .typeError
                else State.ret (.num (.fromBig (40 + count))) k
    (some next,{ w with count, correct := w.correct && Intrinsic.same receiver w.expected })
  | _, w => (none,{w with correct := false})

private def render : Completion → Option String
  | .ok (.num n) => if n.isInteger then some (toString n.asInt) else none
  | .ok (.bool b) => some (toString b)
  | .error .typeError => some "TypeError"
  | _ => none

private def observeOne (p : Program) (f : Proc) (v : Value) (isThrowing : Bool) : IO Unit := do
  let (.done c,w,events) := execute p getter 100 (start f [v]) {expected := v, isThrowing}
    | throw (IO.userError "Unexpected primitive lookup")
  let some result := render c | throw (IO.userError "Unsupported answer")
  let accepted := (ECMA.Purity.Text.eval p 8 f [v]).isSome
  unless w.correct && events.length == w.count && accepted == events.isEmpty do
    throw (IO.userError "Inconsistent receiver, trace or access check")
  IO.println s!"{result} {w.count} {w.correct} {accepted}"

private def shape (units : JSText.Units) : IO Unit := do
  let d := Box.descriptor units
  let .data (.prim (.num n)) writable := d.kind
    | throw (IO.userError "Unexpected own length descriptor")
  IO.println s!"own {n.asInt} {writable} {d.enumerable} {d.configurable}"

-- The primitive evaluator intentionally has no object values. Use the
-- ordinary object model to test a getter on a structural lookalike.
private def lookalike (inherited : Bool) : IO Unit := do
  let owner : Objects.Obj := {props := [(Box.key,⟨.accessor (some 7) none,false,true⟩)]}
  let heap : Objects.Heap := fun x => if x == 0 && inherited then {proto := some 1} else owner
  let hooks : Objects.Hooks := fun _ _ _ => Objects.ret (.prim (.num (.fromBig 41)))
  let some ⟨_,.ok (.prim (.num n)),[.call 7 (.ref 0) []]⟩ :=
      Objects.ordinaryGet hooks 2 0 Box.key (.ref 0) heap
    | throw (IO.userError "Expected getter with original receiver")
  IO.println s!"lookalike {inherited} {n.asInt} 1 true"

def runAll (js : String) : IO Unit := do
  let some p := ECMA.read (Source.letters js) | throw (IO.userError "Unsupported JavaScript")
  unless p.length == 4 && decide (Approved p) && decide (Scoped p) do
    throw (IO.userError "Wrong program or unsupported ambient operation")
  for units in texts do
    shape units
    for f in p do observeOne p f (.str units) false
  let some guarded := p[1]? | throw (IO.userError "Missing guarded procedure")
  observeOne p guarded .null false
  for n in numbers do
    for throwing in [false,true] do
      for f in p do observeOne p f (.num n) throwing
  for inherited in [false,true] do lookalike inherited

end Checked
end PureTextCases

def main : IO Unit := do
  PureTextCases.Checked.runAll (← (← IO.getStdin).readToEnd)
