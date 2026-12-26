import RegExpMatch

namespace ECMA.RegExp
open JSText

/- One consuming step of a run is exactly a partial derivative. In a
   concatenation, the first character can come from the second operand
   only if the first admits an empty run at this position. -/
theorem consumes (m : Bool) (p : Pattern) (a : Context) (u : Nat) (xs : Codes)
    (b : Context) (rest : Codes) :
    (Run m p a (u :: xs) b rest ∧ rest.length ≤ xs.length) ↔
      ∃ q ∈ p.derive a (mark m u) u, Run m q (mark m u) xs b rest := by
  induction p generalizing a u xs b rest with
  | eps | begin | finish | wordBoundary =>
      constructor
      · rintro ⟨h, lt⟩; cases h <;> simp at lt <;> omega
      · simp [Pattern.derive]
  | atom cls =>
      constructor
      · rintro ⟨run, _⟩
        cases run with
        | atom matched => exact ⟨.eps, by simp [Pattern.derive, matched], .eps⟩
      · rintro ⟨p, h, run⟩
        rw [Pattern.derive] at h
        split at h
        · rename_i matched
          simp at h
          subst p
          cases run
          exact ⟨.atom matched, Nat.le_refl _⟩
        · simp at h
  | alt p q ih jh =>
      rw [Pattern.derive]
      constructor
      · rintro ⟨run, lt⟩
        cases run with
        | left l =>
            obtain ⟨e, mem, r⟩ := (ih ..).mp ⟨l, lt⟩
            exact ⟨e, List.mem_append_left _ mem, r⟩
        | right r =>
            obtain ⟨e, mem, r⟩ := (jh ..).mp ⟨r, lt⟩
            exact ⟨e, List.mem_append_right _ mem, r⟩
      · rintro ⟨e, mem, run⟩
        rcases List.mem_append.mp mem with h | h
        · obtain ⟨r, lt⟩ := (ih ..).mpr ⟨e, h, run⟩
          exact ⟨.left r, lt⟩
        · obtain ⟨r, lt⟩ := (jh ..).mpr ⟨e, h, run⟩
          exact ⟨.right r, lt⟩
  | seq p q ih jh =>
      rw [Pattern.derive]
      constructor
      · rintro ⟨run, lt⟩
        cases run with
        | @seq _ _ _ mid t _ _ _ l r =>
            by_cases consumesLeft : t.length ≤ xs.length
            · obtain ⟨e, mem, l'⟩ := (ih ..).mp ⟨l, consumesLeft⟩
              exact ⟨.seq e q, List.mem_append_left _ (List.mem_map.mpr ⟨e, mem, rfl⟩),
                .seq l' r⟩
            · obtain ⟨rfl, rfl⟩ := l.unchanged (by simp; omega)
              have nullable : p.nullable a (mark m u) = true := (run_nullable ..).mp l
              obtain ⟨e, mem, r'⟩ := (jh ..).mp ⟨r, lt⟩
              exact ⟨e, List.mem_append_right _ (by rw [ite_eq_left nullable]; exact mem), r'⟩
      · rintro ⟨e, mem, run⟩
        rcases List.mem_append.mp mem with h | h
        · obtain ⟨e, hm, rfl⟩ := List.mem_map.mp h
          have bound := run.le
          cases run with
          | seq l r =>
              obtain ⟨l', _⟩ := (ih ..).mpr ⟨e, hm, l⟩
              exact ⟨.seq l' r, bound⟩
        · split at h
          · rename_i nullable
            obtain ⟨r, lt⟩ := (jh ..).mpr ⟨e, h, run⟩
            exact ⟨.seq ((run_nullable m p a (u :: xs)).mpr nullable) r, lt⟩
          · simp at h
  | star p ih =>
      rw [Pattern.derive]
      constructor
      · rintro ⟨run, lt⟩
        cases run with
        | stop => simp at lt <;> omega
        | more l progress r =>
            obtain ⟨e, mem, l'⟩ := (ih ..).mp ⟨l, Nat.le_of_lt_succ progress⟩
            exact ⟨.seq e (.star p), List.mem_map.mpr ⟨e, mem, rfl⟩, .seq l' r⟩
      · rintro ⟨e, mem, run⟩
        obtain ⟨e, hm, rfl⟩ := List.mem_map.mp mem
        have bound := run.le
        cases run with
        | seq l r =>
            obtain ⟨l', lt⟩ := (ih ..).mpr ⟨e, hm, l⟩
            exact ⟨.more l' (Nat.lt_succ_of_le lt) r, bound⟩


theorem whole_empty (m : Bool) (p : Pattern) (a : Context) :
    Whole m p a [] ↔ p.nullable a outside = true := by
  rw [show p.nullable a outside = p.nullable a (endHint m []) from rfl, ← run_nullable]
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨rfl, _⟩ := h.unchanged (Nat.le_refl _)
    exact h
  · exact fun h => ⟨a, h⟩

theorem whole_cons (m : Bool) (p : Pattern) (a : Context) (u : Nat) (xs : Codes) :
    Whole m p a (u :: xs) ↔ ∃ q ∈ p.derive a (mark m u) u, Whole m q (mark m u) xs := by
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨q, m, r⟩ := (consumes ..).mp ⟨h, Nat.zero_le _⟩
    exact ⟨q, m, b, r⟩
  · rintro ⟨q, m, b, r⟩
    exact ⟨b, ((consumes ..).mpr ⟨q, m, r⟩).1⟩

end ECMA.RegExp
