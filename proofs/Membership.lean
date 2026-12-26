import Truth

namespace JSNumber

-- Array.includes uses SameValueZero. In contrast to strict equality,
-- all NaN encodings match. Object.is also observes the sign of zero.
def sameZero (x y : JSNumber) : Bool :=
  x.eq y || (x.isNaN && y.isNaN)

theorem sameZero_iff (x y : JSNumber) : x.sameZero y = true ↔ x.raw = y.raw := by
  cases x <;> cases y <;> simp [sameZero]

@[simp] theorem sameZero_self (x : JSNumber) : x.sameZero x = true :=
  (sameZero_iff ..).mpr rfl

theorem sameZero_comm (x y : JSNumber) : x.sameZero y = y.sameZero x := by
  rw [Bool.eq_iff_iff, sameZero_iff, sameZero_iff, eq_comm]

theorem strict_iff (x y : JSNumber) :
    x.eq y = true ↔ x.sameZero y = true ∧ x.isNaN = false := by
  rw [sameZero_iff]
  cases x <;> cases y <;> simp

theorem object_is_iff (x y : JSNumber) :
    x.same y = true ↔ x.sameZero y = true ∧ x.isNegZero = y.isNegZero := by
  rw [sameZero_iff, same, decide_eq_true_eq, ← ext]

end JSNumber

namespace Primitive

@[simp] def Value.identical : Value → Value → Bool
  | .num a, .num b => a.same b
  | a, b => a.same b

@[simp] def Value.sameZero : Value → Value → Bool
  | .num a, .num b => a.sameZero b
  | a, b => a.same b

theorem identical_iff (x y : Value) : x.identical y = true ↔ x = y := by
  cases x <;> cases y <;> simp [JSNumber.same]

theorem sameZero_iff (x y : Value) :
    x.sameZero y = true ↔ collapseZero x = collapseZero y := by
  cases x <;> cases y <;> simp [collapseZero, JSNumber.sameZero_iff]
  rename_i a b
  cases a <;> cases b <;> simp [unsignedZero]

end Primitive

namespace JSNumber

def includes (xs : List JSNumber) (x : JSNumber) := xs.any (fun a => a.sameZero x)

theorem includes_iff (xs : List JSNumber) (x : JSNumber) :
    includes xs x = true ↔ ∃ a ∈ xs, a.raw = x.raw := by
  simp [includes, sameZero_iff]

theorem includes_nan (xs : List JSNumber) :
    includes xs nan = true ↔ nan ∈ xs := by
  rw [includes_iff]
  exact ⟨by
    rintro ⟨a, ha, he⟩
    cases a <;> simp_all, fun h => ⟨_, h, rfl⟩⟩

theorem includes_zero (xs : List JSNumber) (x : JSNumber) (hx : x.raw = .ord 0) :
    includes xs x = true ↔ ord 0 ∈ xs ∨ negZero ∈ xs := by
  rw [includes_iff, hx]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a <;> simp_all
  · rintro (h | h)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩

theorem includes_split (xs : List JSNumber) (x : JSNumber) :
    includes xs x = (xs.any (fun a => a.eq x) ||
      (x.isNaN && xs.any (fun a => a.isNaN))) := by
  rw [Bool.eq_iff_iff]
  simp only [includes, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, sameZero]
  grind

theorem includes_strict (xs : List JSNumber) (x : JSNumber) (hx : x.isNaN = false) :
    includes xs x = xs.any (fun a => a.eq x) := by
  rw [includes_split, hx]; simp

@[simp] theorem includes_ord (xs : List JSNumber) (r : Int) :
    includes xs (.ord r) = xs.any (fun a => a.eq (.ord r)) := includes_strict _ _ rfl

@[simp] theorem includes_negZero (xs : List JSNumber) :
    includes xs negZero = xs.any (fun a => a.eq negZero) := includes_strict _ _ rfl

@[simp] theorem includes_not_a_number (xs : List JSNumber) :
    includes xs nan = xs.any (fun a => a.isNaN) := by
  simp [includes_split]

end JSNumber
