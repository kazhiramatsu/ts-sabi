import LengthComparison
import Effects

namespace JSNumber

theorem difference_raw (n k : Nat) (hn : n ≤ 2 ^ 53) (hk : k ≤ 2 ^ 53) :
    ((fromBig n).sub (fromBig k)).raw = (fromBig ((n : Int) - k)).raw := by
  obtain ⟨a, ra, ha, ua⟩ := fromBig_exact n hn
  obtain ⟨b, rb, hb, ub⟩ := fromBig_exact k hk
  rw [sub_raw, ra, rb, rounded_fromBig ((n : Int) - k), raw_ord]
  simp only [JSNum.sub, JSNum.neg, JSNum.add, JSNum.addRanks, Int.natAbs_neg,
    Nat.ne_of_lt ha, Nat.ne_of_lt hb, ↓reduceIte, JSNum.unscale_neg, ua, ub, Int.sub_mul]
  rfl

theorem index_congr {x y : JSNumber} (h : x.raw = y.raw) : x.index? = y.index? := by
  apply Option.ext
  intro k
  simp only [position_iff, Position, h]

theorem negative_index {z : Int} (hz : z < 0) (h : z.natAbs ≤ 2 ^ 53) :
    (fromBig z).index? = none := by
  obtain ⟨i, hi, _, units⟩ := fromBig_exact z h
  cases key : (fromBig z).index? with
  | none => rfl
  | some n =>
    obtain ⟨r, hr, nonneg, _⟩ := (position_iff _ _).mp key
    rw [hi] at hr
    cases hr
    have ge := JSNum.unscale_mono nonneg
    have neg := Int.mul_neg_of_neg_of_pos hz (show (0 : Int) < JSNum.scale by
      exact_mod_cast JSNum.scale_pos)
    rw [JSNum.unscale_zero, units] at ge
    exact (Int.not_lt_of_ge ge neg).elim

theorem difference_index (n k : Nat) (hn : n ≤ 2 ^ 53) (hk : k ≤ 2 ^ 53) :
    ((fromBig n).sub (fromBig k)).index? = if k ≤ n then some (n-k) else none := by
  rw [index_congr (difference_raw n k hn hk)]
  split
  next h =>
    rw [← Int.ofNat_sub h]
    exact length_index _ (by omega)
  next h => exact negative_index (by omega) (by omega)

end JSNumber

namespace Term

theorem execute_computed {α β γ δ : Type} (xs : Term α) (f : α → β) (b : γ) (op : β → γ → δ) :
    (binary (unary xs f) (ret b) op).execute = xs.execute.map (fun v => op (f v) b) := by
  rw [execute_binary, execute, unary_out, Outcome.observe_unary, ← execute]
  cases xs.execute <;> rfl

theorem computed_index {α : Type} [Inhabited α] (xs : Term (List α)) (k : Nat)
    (f : List α → JSNumber) (b : JSNumber) (op : JSNumber → JSNumber → JSNumber)
    (spec : ∀ vs, xs.execute = .ok vs →
      (op (f vs) b).index? = if k ≤ vs.length then some (vs.length-k) else none) :
    (byNumber xs (binary (unary xs f) (ret b) op)).execute = (fromEnd xs k).execute := by
  rw [execute_byNumber, execute_computed, execute_fromEnd]
  cases h : xs.execute with
  | error => rfl
  | ok vs =>
    simp only [Except.bind, Except.map, spec vs h]
    split <;> rfl

theorem end_index {α : Type} [Inhabited α] (xs : Term (List α)) (k : Nat)
    (hx : ∀ values, xs.execute = .ok values → values.length ≤ 2 ^ 53) (hk : k ≤ 2 ^ 53) :
    (byNumber xs (binary (unary xs (fun v => JSNumber.fromBig (v.length : Int)))
      (ret (JSNumber.fromBig k)) JSNumber.sub)).execute = (fromEnd xs k).execute := by
  apply computed_index
  exact fun values h => JSNumber.difference_index _ k (hx _ h) hk

end Term
