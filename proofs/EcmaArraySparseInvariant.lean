import EcmaArraySparse

/- Every operation preserves the array length invariant and the exact
   highest non-configurable index, including a failed partial shrink. -/
namespace ECMA.Arrays.Sparse
open Primitive

variable {s : State} {k : Key} {cell : Cell} {n : Nat}

theorem dense_valid (xs : List Value) (valid : xs.length < NativeArray.limit) :
    Valid (State.dense xs) := by
  refine ⟨Nat.le_of_lt_succ valid, ?_, Nat.zero_le _, ?_, ?_⟩
  · intro key c found
    cases key with
    | other => exact Nat.zero_le _
    | nat i =>
      obtain ⟨x, read, _⟩ := Option.map_eq_some_iff.mp found
      have := (List.getElem?_eq_some_iff.mp read).choose
      rw [Key.bound]
      split
      · exact this
      · exact Nat.zero_le _
  · intro key c found lock
    cases key with
    | other => cases found
    | nat i =>
      obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp found
      cases lock
  · exact fun nonzero => False.elim (nonzero rfl)

theorem Valid.absent (ok : Valid s) (outside : s.length < k.bound) : s.slots k = none := by
  cases h : s.slots k with
  | none => rfl
  | some cell => exact False.elim ((Nat.not_le_of_lt outside) (ok.bounded k cell h))

theorem Valid.configurable (ok : Valid s) (higher : s.barrier < k.bound)
    (found : s.slots k = some cell) : cell.configurable = true := by
  cases h : cell.configurable with
  | true => rfl
  | false => exact False.elim ((Nat.not_le_of_lt higher) (ok.locked k cell found h))

theorem Valid.blocked (ok : Valid s) (smaller : n < s.barrier) :
    ∃ i cell, n ≤ i ∧ i + 1 = s.barrier ∧ s.slots (.nat i) = some cell ∧
      cell.configurable = false := by
  obtain ⟨key, c, found, lock, eq⟩ := ok.reached (by omega)
  cases key with
  | other => simp [Key.bound] at eq; omega
  | nat i =>
    rw [Key.bound] at eq
    split at eq
    · exact ⟨i, c, by omega, eq, found, lock⟩
    · omega

-- Writing a value changes neither the configurability of an existing
-- property nor the identity of the highest non-configurable one.
theorem Valid.put (ok : Valid s) (k : Key) (cell : Cell)
    (same : cell.configurable = (s.slots k).all Cell.configurable) :
    Valid (s.put k cell) := by
  refine ⟨Nat.max_le.mpr ⟨ok.length, k.bounded⟩, ?_, Nat.le_trans ok.below (Nat.le_max_left ..), ?_, ?_⟩
  · intro j c found
    by_cases eq : j = k
    · subst j; exact Nat.le_max_right ..
    · have prior : s.slots j = some c := by simpa [State.put, State.replace, eq] using found
      exact Nat.le_trans (ok.bounded j c prior) (Nat.le_max_left ..)
  · intro j c found locked
    by_cases eq : j = k
    · subst j
      simp [State.put, State.replace] at found
      subst c
      cases prior : s.slots k with
      | none => simp [prior, locked] at same
      | some old =>
        apply ok.locked k old prior
        simpa [prior, locked] using same.symm
    · exact ok.locked j c (by simpa [State.put, State.replace, eq] using found) locked
  · intro nonzero
    obtain ⟨j, old, found, locked, highest⟩ := ok.reached nonzero
    by_cases eq : j = k
    · subst j
      exact ⟨k, cell, by simp [State.put, State.replace], by simp [same, found, locked], highest⟩
    · exact ⟨j, old, by simp [State.put, State.replace, eq, found], locked, highest⟩

theorem Valid.write (ok : Valid s) (k : Key) (v : Value) : Valid (s.write k v).state := by
  rw [State.write]
  split
  · exact ok
  · cases prior : s.slots k with
    | none =>
      simp only
      split
      · exact ok.put k { value := v } (by simp [prior])
      · exact ok
    | some old =>
      simp only
      split
      · exact ok.put k { old with value := v } (by simp [prior])
      · exact ok

theorem Valid.erase (ok : Valid s) (k : Key) : Valid (s.erase k).state := by
  rw [State.erase]
  split
  next allowed =>
    have prior : ∀ j c, (s.replace k none).slots j = some c → s.slots j = some c := by
      intro j c found
      by_cases eq : j = k <;> simp_all [State.replace]
    refine ⟨ok.length, fun j c h => ok.bounded j c (prior j c h), ok.below,
      fun j c h => ok.locked j c (prior j c h), ?_⟩
    intro nonzero
    obtain ⟨j, old, found, lock, top⟩ := ok.reached nonzero
    have neq : j ≠ k := by rintro rfl; simp [found, lock] at allowed
    exact ⟨j, old, by simp [done, State.replace, neq, found], lock, top⟩
  · exact ok

theorem Valid.pin (ok : Valid s) (k : Key) : Valid (s.pin k) := by
  rw [State.pin]
  cases prior : s.slots k with
  | none => exact ok
  | some old =>
    simp only
    refine ⟨ok.length, ?_, Nat.max_le.mpr ⟨ok.below, ok.bounded k old prior⟩, ?_, ?_⟩
    · intro j c found
      by_cases eq : j = k
      · subst j; exact ok.bounded k old prior
      · exact ok.bounded j c (by simpa [State.replace, eq] using found)
    · intro j c found locked
      by_cases eq : j = k
      · subst j; exact Nat.le_max_right ..
      · exact Nat.le_trans (ok.locked j c (by simpa [State.replace, eq] using found) locked)
          (Nat.le_max_left ..)
    · intro nonzero
      by_cases higher : s.barrier ≤ k.bound
      · exact ⟨k, { old with configurable := false }, by simp [State.replace], rfl,
          (Nat.max_eq_right higher).symm⟩
      · obtain ⟨j, c, found, lock, top⟩ := ok.reached (by omega)
        have neq : j ≠ k := by rintro rfl; omega
        exact ⟨j, c, by simp [State.replace, neq, found], lock,
          top.trans (Nat.max_eq_left (by omega : k.bound ≤ s.barrier)).symm⟩

theorem Valid.cut (ok : Valid s) (length : n ≤ maxLength) (below : s.barrier ≤ n)
    (freeze : Bool) : Valid (s.cut n freeze) := by
  refine ⟨length, ?_, below, ?_, ?_⟩
  · intro k c found
    simp [State.cut] at found
    exact found.1
  · intro k c found locked
    simp [State.cut] at found
    exact ok.locked k c found.2 locked
  · intro nonzero
    obtain ⟨j, c, found, lock, top⟩ := ok.reached nonzero
    exact ⟨j, c, by simp [State.cut, top, below, found], lock, top⟩

theorem Valid.resize (ok : Valid s) (n : Nat) (freeze : Bool) :
    Valid (s.resize n freeze).state := by
  rw [State.resize]
  split
  · exact ok
  next bound =>
    split
    · split <;> exact ok
    · split
      · exact ok.cut (Nat.le_trans ok.below ok.length) (Nat.le_refl _) freeze
      next clear => exact ok.cut (Nat.le_of_not_lt bound) (Nat.le_of_not_lt clear) freeze

theorem Valid.defineLength (ok : Valid s) (x : JSNumber) (freeze : Bool) :
    Valid (s.defineLength x freeze).state := by
  rw [State.defineLength]
  split
  · exact ok.resize _ _
  · exact ok

theorem Valid.assignLength (ok : Valid s) (x : JSNumber) : Valid (s.assignLength x).state := by
  rw [State.assignLength]
  split
  · exact ok.defineLength _ _
  · exact ok

end ECMA.Arrays.Sparse
