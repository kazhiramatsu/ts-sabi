import EcmaArrayRangeCopy

namespace ECMA.Arrays.Sparse.RangeOps
open Primitive Splice

variable {s : State} {low high n : Nat}

theorem slot_effect (ok : Ordinary s) (i : Nat) (slot : Option Value) :
    ∃ t, putSlot s i slot = done t ∧ Ordinary t ∧
      ∀ j, present t j = if j = i then slot else present s j := by
  cases slot with
  | none =>
    rw [putSlot, ok.erase]
    refine ⟨_,rfl,ok.remove _,?_⟩
    intro j
    by_cases h : j = i <;> simp [present, State.replace, h]
  | some v =>
    rw [putSlot, ok.write]
    refine ⟨_,rfl,ok.put ..,?_⟩
    intro j
    by_cases h : j = i <;> simp [present, State.put, State.replace, h]

def swapped (lo hi i : Nat) := if i = lo then hi else if i = hi then lo else i

theorem swap_effect (ok : Ordinary s) (apart : low < high) :
    ∃ t, swap s low high = done t ∧ Ordinary t ∧
      ∀ i, present t i = present s (swapped low high i) := by
  simp only [swap]
  split
  next holes =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at holes
    refine ⟨s,rfl,ok,?_⟩
    intro i
    rw [swapped]
    split
    · subst i; rw [holes.1, holes.2]
    · split
      · subst i; rw [holes.1, holes.2]
      · rfl
  next writes =>
    obtain ⟨u,first,h,atLow⟩ := slot_effect ok low (present s high)
    obtain ⟨t,second,valid,atHigh⟩ := slot_effect h high (present s low)
    rw [first]
    refine ⟨t,second,valid,?_⟩
    intro i
    rw [atHigh, atLow, swapped]
    by_cases lo : i = low
    · simp [lo, Nat.ne_of_lt apart]
    · by_cases hi : i = high <;> simp [hi, lo, Nat.ne_of_gt apart]

def reflect (start stop i : Nat) :=
  if start ≤ i ∧ i < stop then start + stop - 1 - i else i

private theorem peel (room : low+2 ≤ high) (i : Nat) :
    swapped low (high-1) (reflect (low+1) (high-1) i) = reflect low high i := by
  rw [reflect, reflect, swapped]
  split <;> split <;> split <;> first | omega | split <;> omega

theorem swaps_effect (ok : Ordinary s) (lo : low + 2*n ≤ high) (hi : high ≤ low + 2*n + 1) :
    ∃ t, swaps s low high n = done t ∧ Ordinary t ∧
      ∀ i, present t i = present s (reflect low high i) := by
  induction n generalizing s low high with
  | zero =>
    refine ⟨s,rfl,ok,?_⟩
    intro i
    rw [show reflect low high i = i by rw [reflect]; split <;> omega]
  | succ n ih =>
    obtain ⟨u,step,h,outer⟩ := swap_effect ok (show low < high-1 by omega)
    obtain ⟨t,rest,valid,inner⟩ := ih h (show low+1+2*n ≤ high-1 by omega) (by omega)
    rw [swaps, step]
    refine ⟨t,rest,valid,?_⟩
    intro i
    rw [inner, outer, peel (by omega)]

theorem reverse_effect (ok : Ordinary s) :
    ∃ t, Method.reverse.run s = done t ∧ Ordinary t ∧
      ∀ i, i < s.length → present t i = present s (s.length-1-i) := by
  obtain ⟨t,step,valid,read⟩ := swaps_effect ok (show 0+2*(s.length/2) ≤ s.length by omega) (by omega)
  refine ⟨t,step,valid,?_⟩
  intro i inside
  rw [read]
  simp [reflect, inside]

theorem reverse_copy (s : State) (i : Nat) (inside : i < s.length) :
    present (reversed s) i = some ((present s (s.length-1-i)).getD .undef) := by
  rw [reversed, fresh_read inside]
  rfl

end ECMA.Arrays.Sparse.RangeOps
