import Translation
import NativeText

instance (x : JSNum) : Decidable x.Valid := by
  cases x <;> unfold JSNum.Valid <;> infer_instance

instance (x : JSNumber) : Decidable x.Valid := by
  unfold JSNumber.Valid
  infer_instance

namespace Primitive

@[simp] def Value.nullish : Value → Bool
  | .null | .undef => true
  | _ => false

theorem nullish_iff (x : Value) :
    x.nullish = true ↔ x = .null ∨ x = .undef := by cases x <;> simp

@[simp] def Value.Valid : Value → Prop
  | .num n => n.Valid
  | .str s => JSText.Valid s
  | _ => True

instance (x : Value) : Decidable x.Valid := by
  cases x <;> unfold Value.Valid <;> infer_instance

theorem representative_valid (a : Atom) : (representative a).Valid := by
  cases a <;> simp [representative]

end Primitive

open Primitive

namespace Outcome

def coalesce (x y : Outcome Value) : Outcome Value :=
  bind x fun v => branch (ret v.nullish) y (ret v)

theorem coalesce_run (x y : Outcome Value) : (coalesce x y).run =
    x.run.bind (fun v => if v.nullish then y.run else some v) := by
  unfold coalesce
  simp only [run_bind, run_branch, run_ret, Option.bind_some]

theorem coalesce_fault (x y : Outcome Value) : (coalesce x y).failure =
    if !x.ok then x.failure else if x.value.nullish then y.failure else none := by
  rw [coalesce, failure_bind, failure_branch]
  cases x.ok <;> cases x.value.nullish <;> simp [failure]

def restrictValue (allowed : List Atom) (x : Outcome Value) :=
  bind x fun v => ⟨v, allowed.contains v.tag, .projection⟩

theorem restrict_run (allowed : List Atom) (x : Outcome Value) :
    (restrictValue allowed x).run = x.run.filter (fun v => allowed.contains v.tag) := by
  rw [restrictValue, run_bind]
  cases x.run <;> simp [run, Option.filter]

end Outcome

namespace Term

def coalesce (x y : Term Value) : Term Value :=
  ⟨x.eval.bind (fun v => if v.nullish then y.eval else some v),
   Outcome.coalesce x.out y.out, by rw [Outcome.coalesce_run, x.preserves, y.preserves]⟩

def restrictValue (allowed : List Atom) (x : Term Value) : Term Value :=
  ⟨x.eval.filter (fun v => allowed.contains v.tag),
   Outcome.restrictValue allowed x.out, by rw [Outcome.restrict_run, x.preserves]⟩

@[simp] theorem coalesce_out (x y : Term Value) :
    (coalesce x y).out = Outcome.coalesce x.out y.out := rfl

@[simp] theorem restrict_value_out (allowed : List Atom) (x : Term Value) :
    (restrictValue allowed x).out = Outcome.restrictValue allowed x.out := rfl

theorem allowed_iff (allowed : List Atom) (x : Term Value) (v : Value) :
    (restrictValue allowed x).eval = some v ↔ x.eval = some v ∧ v.tag ∈ allowed := by
  change x.eval.filter (fun x => allowed.contains x.tag) = some v ↔ _
  simp

end Term

attribute [simp] Outcome.coalesce Outcome.restrictValue
