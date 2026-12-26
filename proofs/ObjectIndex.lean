import ObjectOrdinary

/- Canonical decimal property names have no collisions. The encoding
   itself is injective on all naturals, while ArrayIndex recognizes only
   the ECMAScript interval [0, 2^32 - 2]. -/
namespace ECMA.Objects.Key

private theorem unit_value (n : Nat) :
    (48 + n % 10).toUInt16.toNat = 48 + n % 10 := by
  rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt]
  omega

private def readDigit (n : Nat) (u : UInt16) := 10*n + u.toNat - 48

private theorem read_digits {n fuel : Nat} (room : n < fuel) (tail : List UInt16) :
    (digits fuel n tail).foldl readDigit 0 = tail.foldl readDigit n := by
  induction fuel generalizing n tail with
  | zero => omega
  | succ fuel ih =>
    rw [digits]
    split
    · simp only [List.foldl_cons,readDigit,unit_value]
      congr 1
      omega
    · rw [ih (show n / 10 < fuel by omega),List.foldl_cons]
      congr 1
      unfold readDigit
      rw [unit_value]
      omega

theorem index_injective : Function.Injective index := by
  intro n m same
  have read := congrArg (fun ds : List UInt16 => ds.foldl readDigit 0) (Key.str.inj same)
  simpa only [read_digits (Nat.lt_succ_self _),List.foldl_nil] using read

theorem index_eq_iff {m n : Nat} : index m = index n ↔ m = n := index_injective.eq_iff

private theorem digits_range {n fuel : Nat} {tail : List UInt16}
    (ok : ∀ u ∈ tail, 48 ≤ u.toNat ∧ u.toNat ≤ 57) :
    ∀ u ∈ digits fuel n tail, 48 ≤ u.toNat ∧ u.toNat ≤ 57 := by
  induction fuel generalizing n tail with
  | zero => exact ok
  | succ fuel ih =>
    have step : ∀ u ∈ (48 + n % 10).toUInt16 :: tail, 48 ≤ u.toNat ∧ u.toNat ≤ 57 := by
      intro u h
      rcases List.mem_cons.mp h with rfl | old
      · rw [unit_value]
        omega
      · exact ok u old
    rw [digits]
    split
    · exact step
    · exact ih step

theorem index_units {n : Nat} {ds : List UInt16} (encoded : index n = .str ds) :
    ∀ u ∈ ds, 48 ≤ u.toNat ∧ u.toNat ≤ 57 := by
  cases encoded
  exact digits_range (by simp)

private theorem scan_digits {n fuel : Nat} (room : n < fuel) (small : n < 4294967295)
    (tail : List UInt16) :
    scanIndex 0 (digits fuel n tail) = scanIndex n tail := by
  induction fuel generalizing n tail with
  | zero => omega
  | succ fuel ih =>
    rw [digits]
    split
    · rw [scanIndex,unit_value]
      dsimp only
      split
      · congr 1
        omega
      · simp at *
        omega
    · rw [ih (show n/10 < fuel by omega) (by omega),scanIndex,unit_value]
      dsimp only
      split
      · congr 1
        omega
      · simp at *
        omega

theorem arrayIndex_index {n : Nat} (small : n < 4294967295) :
    (index n).arrayIndex = some n := by
  simp [index,arrayIndex,scan_digits (Nat.lt_succ_self n) small,scanIndex,small,_root_.guard]

theorem arrayIndex_iff {k : Key} {n : Nat} :
    k.arrayIndex = some n ↔ n < 4294967295 ∧ k = index n := by
  constructor
  · cases k with
    | sym => intro eq; contradiction
    | str ds =>
      intro eq
      obtain ⟨i,_,ok⟩ := Option.bind_eq_some_iff.mp eq
      simp [ _root_.guard ] at ok
      split at ok
      · simp_all
      · contradiction
  · rintro ⟨small,rfl⟩
    exact arrayIndex_index small

theorem arrayIndex_overflow {n : Nat} (large : 4294967295 ≤ n) :
    (index n).arrayIndex = none := by
  cases result : (index n).arrayIndex with
  | none => rfl
  | some i =>
    obtain ⟨small,eq⟩ := arrayIndex_iff.mp result
    rw [index_injective eq] at large
    omega

end ECMA.Objects.Key
