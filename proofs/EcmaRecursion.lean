import EcmaEvalComplete
import EcmaReduce
import EcmaSource

/- A decreasing call may revisit a procedure. Its evaluator depth depends
   on the actual input. The evaluator and interpreter keep their existing
   meanings, including the distinction between a throw and no answer. -/
namespace ECMA.Recursion
open Primitive

variable {p : Program} {f : Proc} {vs : List Value} {c : Completion}
    {h : Eval.Handler} {depth : Nat}

-- A caller may rely on any previously established terminating call.
-- This condition says nothing about a call with no derivation.
def Complete (p : Program) (h : Eval.Handler) : Prop :=
  ∀ ⦃f vs c⦄, Red p (start f vs) c → h f vs = some c

theorem Complete.known (all : Complete p h) (hit : Eval.eval p depth f vs = some c) :
    h f vs = some c :=
  all (Eval.red hit)

private theorem handler (p : Program) : ∃ h, Complete p h ∧ Eval.Handles p h := by
  classical
  let apply : Eval.Handler := fun f vs =>
    if ex : ∃ c, Red p (start f vs) c then some ex.choose else none
  refine ⟨apply,?_,?_⟩
  · intro f vs c done
    have ex : ∃ c, Red p (start f vs) c := ⟨c,done⟩
    rw [show apply f vs = some ex.choose by simp [apply,ex]]
    exact congrArg some (ex.choose_spec.unique done)
  · intro f vs c hit
    unfold apply at hit
    split at hit
    · rename_i ex
      obtain rfl := Option.some.inj hit
      obtain ⟨n,run⟩ := Eval.eval_iff.mp ex.choose_spec
      exact Eval.eval_sound p n f vs run
    · contradiction

-- Use only the body's actual evaluation and facts about its callees.
-- A proof must work for every complete handler, in particular the sound
-- one constructed above from the operational semantics.
theorem body (proof : ∀ h, Complete p h →
    Eval.Symbolic.term p h (f.enter vs) f.body = some c) : Red p (start f vs) c := by
  obtain ⟨apply,all,sound⟩ := handler p
  have hit := proof apply all
  rw [Eval.Symbolic.term_eq] at hit
  apply Eval.expr_sound sound _ _ hit (k := [])
  cases c with
  | ok => exact .done
  | error => exact .abrupt

-- The induction step has access to the exact answer at n - 1, including
-- a possible RangeError. It may use it at multiple sites or skip it on
-- a branch. Every other call remains arbitrary in both premises.
theorem countdown (p : Program) (f : Proc) (base : Int → Outcome Int)
    (step : Int → Outcome Int → Outcome Int)
    (initial : ∀ n : Int, n ≤ 0 → Allowed (base n).observe ∧
      ∀ h : Eval.Handler, Eval.Symbolic.term p h (f.enter [.big n]) f.body =
        some (observe Value.big (base n).observe))
    (next : ∀ n : Int, 0 < n → ∀ previous : Outcome Int, Allowed previous.observe →
      Allowed (step n previous).observe ∧ ∀ h : Eval.Handler,
        h f [.big (n-1)] = some (observe Value.big previous.observe) →
        Eval.Symbolic.term p h (f.enter [.big n]) f.body =
          some (observe Value.big (step n previous).observe))
    (n : Int) :
    Allowed (Outcome.descend base step n).observe ∧
      Eval.eval p (n.toNat + 1) f [.big n] =
        some (observe Value.big (Outcome.descend base step n).observe) := by
  induction n using (measure (fun n : Int => n.toNat)).wf.induction with
  | h n ih =>
    rw [Eval.Symbolic.enter]
    by_cases nonpositive : n ≤ 0
    · rw [Outcome.descend_base _ _ _ nonpositive]
      exact ⟨(initial n nonpositive).1,(initial n nonpositive).2 _⟩
    · have pos : 0 < n := by omega
      obtain ⟨safe,ran⟩ := ih (n-1) (Outcome.decreases n pos)
      have depth : (n-1).toNat + 1 = n.toNat := by omega
      rw [depth] at ran
      rw [Outcome.descend_step _ _ _ pos]
      exact ⟨(next n pos _ safe).1,(next n pos _ safe).2 _ ran⟩

end ECMA.Recursion
