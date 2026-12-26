import Outcome

/- Dense, stable arrays. We require accesses to be in bounds even when
   returning undefined would not itself throw in JavaScript. -/
namespace Outcome
variable {α : Type} [Inhabited α]

@[simp] def atIndex (xs : Outcome (List α)) (i : Nat) : Outcome α :=
  bind xs fun values =>
    ⟨values[i]?.getD default, decide (i < values.length), .bounds⟩

@[simp] def fromEnd (xs : Outcome (List α)) (k : Nat) : Outcome α :=
  bind xs fun values =>
    ⟨values[values.length - k]?.getD default,
     decide (0 < k ∧ k ≤ values.length), .bounds⟩

theorem run_index (xs : Outcome (List α)) (i : Nat) :
    (atIndex xs i).run = xs.run.bind (fun values => values[i]?) := by
  rw [atIndex, run_bind]
  cases xs.run with
  | none => rfl
  | some values =>
    by_cases h : i < values.length
    · simp [run, h]
    · simp [run, h]

theorem run_from_end (xs : Outcome (List α)) (k : Nat) :
    (fromEnd xs k).run = xs.run.bind (fun values =>
      if k ≤ values.length then values[values.length - k]? else none) := by
  rw [fromEnd, run_bind]
  cases xs.run with
  | none => rfl
  | some values =>
    by_cases h : k ≤ values.length
    · by_cases hk : k = 0
      · subst k; simp [run]
      · have hpos : 0 < k := by omega
        have hi : values.length - k < values.length := by omega
        simp [run, h, hpos, List.getElem?_eq_getElem hi]
    · simp [run, h]

theorem in_bounds (xs : List α) (i : Nat) :
    (atIndex (ret xs) i).failure = none ↔ i < xs.length := by
  simp [failure]
  exact decide_eq_true_iff

theorem end_in_bounds (xs : List α) (k : Nat) :
    (fromEnd (ret xs) k).failure = none ↔ 0 < k ∧ k ≤ xs.length := by
  simp [failure]
  exact decide_eq_true_iff

end Outcome
