import EffectHeapRead
import EffectHeapTests

/- The input is proofs/objects/transfer.ts. Its output uses the
   compiler's ES2022 and ES module settings. -/
namespace ECMA.Effect.Heap.ReadTests
open Source
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def source := letters
  "interface Cell {
    balance: bigint;
}

export function transfer(left: Cell, right: Cell, n: bigint): void {
    left.balance -= n;
    right.balance += n;
}

function transfer_ensures(
    same: boolean, n: bigint,
    oldLeft: bigint, oldRight: bigint,
    newLeft: bigint, newRight: bigint
): boolean {
    return same
        ? newLeft === oldLeft && newRight === oldRight
        : newLeft === oldLeft - n && newRight === oldRight + n;
}
"

def emitted := letters
  "export function transfer(left, right, n) {
    left.balance -= n;
    right.balance += n;
}
function transfer_ensures(same, n, oldLeft, oldRight, newLeft, newRight) {
    return same
        ? newLeft === oldLeft && newRight === oldRight
        : newLeft === oldLeft - n && newRight === oldRight + n;
}
"

private def variableRef (x : String) := Expr.var (letters x)

def expected : File :=
  ⟨letters "transfer", letters "left", letters "right", letters "n", [.subLeft, .addRight],
    ["same","n","oldLeft","oldRight","newLeft","newRight"].map letters,
    .cond (variableRef "same")
      (.bin .andOp
        (.bin .eq (variableRef "newLeft") (variableRef "oldLeft"))
        (.bin .eq (variableRef "newRight") (variableRef "oldRight")))
      (.bin .andOp
        (.bin .eq (variableRef "newLeft") (.bin .sub (variableRef "oldLeft") (variableRef "n")))
        (.bin .eq (variableRef "newRight") (.bin .add (variableRef "oldRight") (variableRef "n"))))⟩

theorem pair : Corresponds source emitted expected := ⟨by rfl', by rfl'⟩

theorem verified : Correct expected := by
  apply (File.correct_iff _).mpr
  constructor
  · intro n x
    simp [File.probe, expected, advance, Change.update, File.test, File.postLocals,
      parameters, evaluate, environment, Eval.expr, Eval.right, Eval.seq, short, binary,
      strict, truthy, variableRef, List.lookup, letters]
  · intro n x y
    simp [File.probe, expected, advance, Change.update, File.test, File.postLocals,
      parameters, evaluate, environment, Eval.expr, Eval.right, Eval.seq, short, binary,
      strict, truthy, variableRef, List.lookup, letters, bigOp]

theorem program : ProgramCorrect source emitted := pair.correct.mpr verified

variable {h : Memory} {l r : Location}

theorem transfer (n : Int) (left : balance l ∈ h.own) (right : balance r ∈ h.own) :
    runFile (readTS source) (letters "transfer") h l r n = some (Tests.moved h l r n) ∧
    runFile (readJS emitted) (letters "transfer") h l r n = some (Tests.moved h l r n) ∧
    Verified expected h l r n (Tests.moved h l r n) ∧
    replay h (Tests.moved h l r n).writes = some (Tests.moved h l r n).heap := by
  obtain ⟨out, ts, js, ran, _, post, log, _⟩ := pair.call verified n left right
  have eq : out = Tests.moved h l r n := ran.unique (run_sound (Tests.transfer_run left right n))
  subst out
  exact ⟨ts, js, post, log⟩

theorem shared (n : Int) (present : balance l ∈ h.own) :
    runFile (readJS emitted) (letters "transfer") h l l n =
      some ⟨h, .ok .undef, [(balance l, h.data (balance l) - n),
        (balance l, h.data (balance l))]⟩ := by
  rw [(transfer n present present).2.1]
  exact (Tests.transfer_run present present n).symm.trans (Tests.same_object present n)

theorem separate (n : Int) (left : balance l ∈ h.own) (right : balance r ∈ h.own)
    (different : l ≠ r) :
    ∃ out, runFile (readJS emitted) (letters "transfer") h l r n = some out ∧
      out.heap.read (balance l) = some (h.data (balance l) - n) ∧
      out.heap.read (balance r) = some (h.data (balance r) + n) ∧
      out.heap.data (balance l) + out.heap.data (balance r) =
        h.data (balance l) + h.data (balance r) :=
  ⟨_, (transfer n left right).2.1,
    (Tests.different_objects left right different n (run_sound (Tests.transfer_run left right n))).2.2⟩

theorem no_spec_access (h : Memory) (l r : Location) (n : Int) :
    runFile (readJS emitted) (letters "transfer_ensures") h l r n = none := by
  rw [pair.2]
  exact hidden (by change letters "transfer_ensures" ≠ letters "transfer"; decide +kernel)

private def js (body check : String) :=
  letters "export function transfer(left, right, n) {" ++ letters body ++
  letters "} function transfer_ensures(same,n,oldLeft,oldRight,newLeft,newRight) {" ++
  letters check ++ letters "}"

private def good := "left.balance -= n; right.balance += n;"
private def spec := "return same ? newLeft === oldLeft && newRight === oldRight
    : newLeft === oldLeft - n && newRight === oldRight + n;"

-- A valid but altered operation must be re-read as a different body.
private def doubleDebit := js "left.balance -= n; right.balance -= n;" spec
private def wrong : File := { expected with code := [.subLeft, .subRight] }

theorem mutation_parsed : readJS doubleDebit = some wrong := by rfl'

theorem mutation_detected : ¬ ProgramCorrect source doubleDebit := by
  rintro ⟨m, readings, _⟩
  obtain rfl := Option.some.inj (readings.1.symm.trans pair.1)
  have same := congrArg File.code (Option.some.inj (readings.2.symm.trans mutation_parsed))
  change [Change.subLeft, .addRight] = [.subLeft, .subRight] at same
  cases same

theorem alias_counterexample : ¬ Correct wrong := by
  intro ok
  have fails : wrong.probe true 1 5 5 = some (.ok (.bool false)) := by rfl'
  rw [(wrong.correct_iff.mp ok).1] at fails
  cases fails

private def typed (field params : String) :=
  letters "interface Cell {" ++ letters field ++
  letters "} export function transfer(" ++ letters params ++
  letters "): void {" ++ letters good ++
  letters "} function transfer_ensures(same: boolean,n: bigint,oldLeft: bigint,
    oldRight: bigint,newLeft: bigint,newRight: bigint): boolean {" ++ letters spec ++ letters "}"

private def params := "left: Cell, right: Cell, n: bigint"

-- Negative cases vary one part at a time around accepted modules.
example : readTS (typed "balance: bigint;" params) = some expected := by rfl'
example : readJS (js good spec) = some expected := by rfl'
example : readTS emitted = none := by rfl'
example : readJS source = none := by rfl'
example : readTS (typed "readonly balance: bigint;" params) = none := by rfl'
example : readTS (typed "balance: bigint; id: bigint;" params) = none := by rfl'
example : readTS (typed "balance: bigint;" "left: Cell, right: Cell, n") = none := by rfl'
example : readTS (typed "balance: bigint;" "left: Cell, left: Cell, n: bigint") = none := by rfl'
example : readJS (js "" spec) = none := by rfl'
example : readJS (js "left.other -= n;" spec) = none := by rfl'
example : readJS (js "this.balance += n;" spec) = none := by rfl'
example : readJS (js "left.balance - = n;" spec) = none := by rfl'
example : readJS (js "right.balance +/**/= n;" spec) = none := by rfl'
example : readJS (js "left.balance -= n; return;" spec) = none := by rfl'
example : readJS (js good "return n;") = none := by rfl'
example : readJS (js good "return unknown === n;") = none := by rfl'
example : readJS (js good "return left.balance === n;") = none := by rfl'
example : readJS (js good "newLeft = n; return true;") = none := by rfl'
example : readJS (js good "return /*\n*/ true;") = none := by rfl'
example : readJS (emitted ++ letters "sideEffect();") = none := by rfl'

end ECMA.Effect.Heap.ReadTests
