import EcmaRecursion
import EcmaPureRecursion

namespace ECMA.RecursionTests
open Primitive Source.Scalar

-- A recursive function and an ordinary caller which uses it twice.
private def sum : Proc := ⟨[], [], true, [115], [[110]],
  .cond (.bin .le (.var [110]) (.lit (.big 0))) (.lit (.big 0))
    (.bin .add (.var [110]) (.call [115] [.bin .sub (.var [110]) (.lit (.big 1))]))⟩

private def twice : Proc := ⟨[], [], true, [100], [[110]],
  .bin .add (.call [115] [.var [110]]) (.call [115] [.var [110]])⟩

private def program : Program := [sum,twice]

set_option maxRecDepth 4096 in
example : ECMA.read (Source.letters "
  export function s(n){ if(n<=0n) return 0n; return n+s(n-1n); }
  export function d(n){ return s(n)+s(n); }") = some program := by rfl'

example : ¬Bounded program := by decide +kernel

private theorem pureProgram : Purity.Recursive.Certified program :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private def initial (_ : Int) := Outcome.ret (0 : Int)
private def step (n : Int) (r : Outcome Int) := Outcome.binary (Outcome.ret n) r (· + ·)
private def result := Outcome.descend initial step

attribute [local simp] Eval.Symbolic.term_eq Eval.expr Eval.args Eval.right Eval.seq
  ECMA.short ECMA.truthy_eq ECMA.binary ECMA.bigOp ECMA.strict Proc.enter parameters
  List.lookup resolve findProc ECMA.observe ECMA.Allowed Outcome.observe
  initial step twice sum program

private theorem runs (n : Int) :
    Allowed (result n).observe ∧ Eval.eval program (n.toNat+1) sum [.big n] =
      some (observe Value.big (result n).observe) := by
  refine Recursion.countdown program _ initial step ?_ ?_ n
  · intro i le
    simp [le]
  · intro i pos previous safe
    rcases previous with ⟨v,_ | _,fault⟩ <;> simp at safe
    all_goals
      constructor
      · simp [*]
      intro h prior
      simp at prior
      simp [*,Int.not_le.mpr pos]

private theorem total (n : Int) :
    (result n).ok = true ∧ (result n).value + (result n).value =
      if n ≤ 0 then 0 else n * (n+1) := by
  unfold result
  induction n using (measure (fun n : Int => n.toNat)).wf.induction with
  | h n ih =>
    by_cases le : n ≤ 0
    · rw [Outcome.descend_base _ _ _ le]
      simp [le]
    have pos := Int.lt_of_not_ge le
    have previous := ih (n-1) (Outcome.decreases n pos)
    rw [Outcome.descend_step _ _ _ pos]
    simp only [step,Outcome.binary,Outcome.bind,Outcome.ret,Bool.and_true,
      previous.1,true_and,ite_eq_right le]
    split at previous <;> grind

-- The threshold is finite for each bigint. Isolation and the final
-- answer hold for every host, without assuming a uniform recursion cap.
example (n : Int) : Purity.Recursive.Always program 1 [.big n]
    (.ok (.big (if n ≤ 0 then 0 else n * (n+1)))) := by
  apply pureProgram.always.mpr
  refine ⟨twice,rfl,by rfl,?_⟩
  apply Recursion.body
  intro h complete
  have ran := complete.known (runs n).2
  obtain ⟨ok,answer⟩ := total n
  simp [ok] at ran
  simp [ran,answer]

end ECMA.RecursionTests
