import Truth
import Conversion
import NativeArray

/- Retain the cause of failure. The laws below characterize execution by
   ordinary left-to-right exception propagation, including skipped branches.
   Erasing the fault recovers the Option-valued semantics of a Term. -/
namespace Outcome
variable {α β γ : Type}

def observe (x : Outcome α) : Except Fault α :=
  if x.ok then .ok x.value else .error x.fault

theorem observe_ok (x : Outcome α) (v : α) :
    observe x = .ok v ↔ x.run = some v := by
  cases h : x.ok <;> simp [observe, run, h]

theorem observe_error (x : Outcome α) (f : Fault) :
    observe x = .error f ↔ x.failure = some f := by
  cases h : x.ok <;> simp [observe, failure, h]

theorem observe_bind (x : Outcome α) (k : α → Outcome β) :
    (bind x k).observe = x.observe.bind (fun a => (k a).observe) := by
  cases h : x.ok <;> simp [observe, h, Except.bind]

theorem observe_unary (x : Outcome α) (op : α → β) :
    (unary x op).observe = x.observe.map op := by
  rw [unary, observe_bind]
  cases x.observe <;> rfl

theorem observe_binary (x : Outcome α) (y : Outcome β) (op : α → β → γ) :
    (binary x y op).observe = x.observe.bind (fun a => y.observe.map (op a)) := by
  rw [binary, observe_bind]
  simp only [observe_bind]
  cases x.observe <;> cases y.observe <;> rfl

theorem observe_branch (c : Outcome Bool) (t e : Outcome α) :
    (branch c t e).observe = c.observe.bind (fun b => if b then t.observe else e.observe) := by
  cases h : c.ok <;> cases hc : c.value <;> simp [observe, h, hc, Except.bind]

end Outcome

namespace Term
variable {α β γ : Type}

def execute (x : Term α) := x.out.observe

theorem forget_fault (x : Term α) : x.execute.toOption = x.eval := by
  rw [← x.preserves, execute, Outcome.observe, Outcome.run]
  cases x.out.ok <;> rfl

theorem execute_bind (x : Term α) (k : α → Term β) :
    (bind x k).execute = x.execute.bind (fun a => (k a).execute) :=
  Outcome.observe_bind _ _

theorem execute_binary (x : Term α) (y : Term β) (op : α → β → γ) :
    (binary x y op).execute = x.execute.bind (fun a => y.execute.map (op a)) :=
  Outcome.observe_binary _ _ _

theorem execute_branch (c : Term Bool) (t e : Term α) :
    (branch c t e).execute = c.execute.bind (fun b => if b then t.execute else e.execute) :=
  Outcome.observe_branch _ _ _

end Term
