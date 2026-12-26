import Outcome

namespace Outcome
variable {α : Type}

-- No fall-through. The first matching arm supplies both the return
-- value and the failure status. The scrutinee is evaluated once.
@[simp] def selectArm (key : List UInt16)
    (fallback : Outcome α) : List (List UInt16 × Outcome α) → Outcome α
  | [] => fallback
  | (tag, body) :: tail =>
    branch (ret (key == tag)) body (selectArm key fallback tail)

@[simp] def dispatch (key : Outcome (List UInt16))
    (arms : List (List UInt16 × Outcome α)) (fallback : Outcome α) :=
  bind key (fun k => selectArm k fallback arms)

theorem first_match (key : List UInt16) (arms : List (List UInt16 × Outcome α))
    (fallback : Outcome α) :
    selectArm key fallback arms =
      ((arms.find? (fun arm => key == arm.1)).map Prod.snd).getD fallback := by
  induction arms with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨tag, body⟩
    rw [List.find?_cons, selectArm, ih]
    cases key == tag <;> simp

theorem run_switch (key : Outcome (List UInt16)) (arms : List (List UInt16 × Outcome α))
    (fallback : Outcome α) :
    (dispatch key arms fallback).run =
      key.run.bind (fun k =>
        (((arms.find? (fun arm => k == arm.1)).map Prod.snd).getD fallback).run) := by
  rw [dispatch, run_bind]
  simp only [first_match]

def missing [Inhabited α] : Outcome α := ⟨default, false, .noReturn⟩

theorem exhaustive [Inhabited α] (key : List UInt16)
    (arms : List (List UInt16 × Outcome α))
    (h : (dispatch (ret key) arms missing).ok = true) :
    key ∈ arms.map Prod.fst := by
  rw [dispatch, bind] at h
  simp only [ret, Bool.true_and, first_match] at h
  cases e : arms.find? (fun arm => key == arm.1) with
  | none => simp [e, missing] at h
  | some pair =>
    have matched := List.find?_some e
    exact List.mem_map.mpr ⟨pair, List.mem_of_find?_eq_some e,
       (eq_of_beq matched).symm⟩

end Outcome

namespace Outcome

@[simp] def restrictText (labels : List (List UInt16)) (x : Outcome (List UInt16)) :=
  bind x fun v => ⟨v, labels.contains v, .projection⟩

theorem restrictText_spec (labels : List (List UInt16)) (x : Outcome (List UInt16))
    (v : List UInt16) :
    (restrictText labels x).run = some v ↔ x.run = some v ∧ v ∈ labels := by
  rw [restrictText, run_bind]
  cases x.run with
  | none => simp
  | some s =>
    by_cases h : s = v
    · subst s; simp [run]
    · simp [run, h]

end Outcome
