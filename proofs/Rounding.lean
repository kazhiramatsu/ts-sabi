import Std

/- Binary64 magnitudes measured in multiples of the smallest positive
   subnormal, 2^(-1074). Every finite magnitude is integral in this unit.
   Code 2047 * 2^52 is a virtual successor of the largest finite number,
   representing overflow when round-to-nearest chooses this endpoint. -/
namespace Rounding

abbrev radix : Nat := 4503599627370496
abbrev infinity : Nat := 0x7ff0000000000000

def shift (m : Nat) : Nat := m / radix - 1
def payload (m : Nat) : Nat := m - radix * shift m
def units (m : Nat) : Nat := payload m * 2 ^ shift m

theorem payload_range (m : Nat) :
    payload m + radix * shift m = m ∧ payload m < 2 * radix ∧
    (shift m = 0 ∨ radix ≤ payload m) := by
  have h := Nat.div_add_mod m radix
  have k := Nat.mod_lt m (by decide : 0 < radix)
  unfold payload shift radix at *
  omega

private theorem shift_pack (p k : Nat) (hi : p < 2 * radix)
    (lo : k = 0 ∨ radix ≤ p) : shift (p + radix * k) = k := by
  have pos : 0 < radix := by decide
  have lt := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have ge : k = 0 ∨ 1 ≤ p / radix := by
    rw [Nat.le_div_iff_mul_le pos, Nat.one_mul]
    exact lo
  unfold shift
  rw [Nat.add_mul_div_left _ _ pos]
  omega

theorem units_pack (p k : Nat) (hi : p < 2 * radix)
    (lo : k = 0 ∨ radix ≤ p) : units (p + radix * k) = p * 2 ^ k := by
  unfold units payload
  rw [shift_pack p k hi lo, Nat.add_sub_cancel]

theorem units_succ (m : Nat) : units (m+1) = units m + 2 ^ shift m := by
  obtain ⟨heq, hi, lo⟩ := payload_range m
  by_cases h : payload m + 1 < 2 * radix
  · rw [show m+1 = payload m + 1 + radix * shift m by omega,
        units_pack _ _ h (by omega), Nat.succ_mul]
    rfl
  · have hp : payload m + 1 = 2 * radix := by omega
    have hs : m + 1 = radix + radix * (shift m + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [hs, units_pack _ _ (by decide) (by omega), Nat.pow_succ]
    unfold units
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hp]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem units_strict {a b : Nat} (h : a < b) : units a < units b := by
  induction b with
  | zero => omega
  | succ n ih =>
    rw [units_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | eq
    · exact Nat.lt_of_lt_of_le (ih lt) (Nat.le_add_right ..)
    · rw [eq]
      exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem units_mono {a b : Nat} (h : a ≤ b) : units a ≤ units b := by
  rcases Nat.lt_or_eq_of_le h with lt | eq
  · exact Nat.le_of_lt (units_strict lt)
  · exact Nat.le_of_eq (congrArg units eq)

-- First compute the largest code at or below the exact magnitude.
-- log2 fixes the binade, including the constant spacing of subnormals.
def excess (n : Nat) := n.log2 - 52
def floorCode (n : Nat) := n / 2 ^ excess n + radix * excess n

private theorem upper (n : Nat) : n / 2 ^ excess n < 2 * radix := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have exp : n.log2 + 1 ≤ 53 + excess n := by unfold excess; omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) exp
  rw [Nat.pow_add 2 53] at h
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self h

private theorem lower (n : Nat) : excess n = 0 ∨ radix ≤ n / 2 ^ excess n := by
  by_cases h : excess n = 0
  · exact Or.inl h
  right
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  have hn : n ≠ 0 := by intro he; subst n; exact h rfl
  have exp : 52 + excess n ≤ n.log2 := by unfold excess at *; omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) exp
  rw [Nat.pow_add 2 52] at hp
  exact Nat.le_trans hp (Nat.log2_self_le hn)

theorem floor_bounds (n : Nat) : units (floorCode n) ≤ n ∧ n < units (floorCode n + 1) := by
  rw [units_succ]
  unfold floorCode
  rw [units_pack _ _ (upper n) (lower n), shift_pack _ _ (upper n) (lower n)]
  have eq := Nat.div_add_mod n (2 ^ excess n)
  have lt := Nat.mod_lt n (Nat.two_pow_pos (excess n))
  rw [Nat.mul_comm] at eq
  omega

theorem scaled_bounds (n d : Nat) (hd : 0 < d) :
    units (floorCode (n/d)) * d ≤ n ∧ n < units (floorCode (n/d) + 1) * d := by
  obtain ⟨low, high⟩ := floor_bounds (n/d)
  exact ⟨(Nat.le_div_iff_mul_le hd).mp low, (Nat.div_lt_iff_lt_mul hd).mp high⟩

def distance (n d m : Nat) := (n - units m * d) + (units m * d - n)

def choose (n d k : Nat) : Nat :=
  if infinity ≤ k then infinity else
  if distance n d k < distance n d (k+1) ∨
    (distance n d k = distance n d (k+1) ∧ k % 2 = 0)
  then k else k+1

def round (n d : Nat) := choose n d (floorCode (n/d))

def Nearest (n d r : Nat) : Prop :=
  r ≤ infinity ∧ ∀ m, m ≤ infinity →
    distance n d r ≤ distance n d m ∧
    (distance n d r = distance n d m → r = m ∨ r % 2 = 0)

private theorem choose_nearest {n d k : Nat} (hd : 0 < d)
    (lo : units k * d ≤ n) (hi : n < units (k+1) * d) :
    Nearest n d (choose n d k) := by
  unfold choose
  split
  next hk =>
    refine ⟨Nat.le_refl _, ?_⟩
    intro m hm
    rcases Nat.lt_or_eq_of_le hm with lt | eq
    · have x := Nat.mul_lt_mul_of_pos_right (units_strict lt) hd
      have y := Nat.mul_le_mul_right d (units_mono hk)
      unfold distance
      omega
    · subst m; simp
  next hk =>
    have low : ∀ m, m < k → distance n d k < distance n d m := by
      intro m h
      have := Nat.mul_lt_mul_of_pos_right (units_strict h) hd
      unfold distance
      omega
    have high : ∀ m, k + 1 < m → distance n d (k+1) < distance n d m := by
      intro m h
      have := Nat.mul_lt_mul_of_pos_right (units_strict h) hd
      unfold distance
      omega
    split
    all_goals
      refine ⟨by omega, ?_⟩
      intro m hm
      by_cases left : m < k
      · have := low m left; omega
      by_cases right : k + 1 < m
      · have := high m right; omega
      rcases show m = k ∨ m = k+1 by omega with rfl | rfl <;> omega

theorem nearest (n d : Nat) (hd : 0 < d) : Nearest n d (round n d) := by
  obtain ⟨lo, hi⟩ := scaled_bounds n d hd
  exact choose_nearest hd lo hi

private theorem not_both {n d a b : Nat} (hd : 0 < d) (ha : Nearest n d a)
    (hb : Nearest n d b) (h : a < b) : False := by
  obtain ⟨lab, tab⟩ := ha.2 _ hb.1
  obtain ⟨lba, tba⟩ := hb.2 _ ha.1
  have gap : a + 1 < b := by omega
  have between := (ha.2 (a+1) (Nat.le_trans h hb.1)).1
  have lo := Nat.mul_lt_mul_of_pos_right (units_strict (Nat.lt_succ_self a)) hd
  rw [Nat.succ_eq_add_one] at lo
  have hi := Nat.mul_lt_mul_of_pos_right (units_strict gap) hd
  unfold distance at lab lba between
  omega

theorem unique {n d a b : Nat} (hd : 0 < d) (ha : Nearest n d a) (hb : Nearest n d b) :
    a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact (not_both hd ha hb lt).elim
  · exact eq
  · exact (not_both hd hb ha gt).elim

theorem round_iff {n d r : Nat} (hd : 0 < d) : round n d = r ↔ Nearest n d r :=
  ⟨fun h => h ▸ nearest n d hd, fun h => unique hd (nearest n d hd) h⟩

theorem units_injective {a b : Nat} (h : units a = units b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · have := units_strict lt; omega
  · exact eq
  · have := units_strict gt; omega

theorem round_exact {m d : Nat} (hm : m ≤ infinity) (hd : 0 < d) :
    round (units m * d) d = m := by
  apply (round_iff hd).mpr
  refine ⟨hm, fun k _ => ?_⟩
  unfold distance
  refine ⟨by omega, fun eq => Or.inl ?_⟩
  have heq : units m * d = units k * d := by omega
  exact units_injective (Nat.eq_of_mul_eq_mul_right hd heq)

theorem round_mono {n m d : Nat} (hd : 0 < d) (h : n ≤ m) :
    round n d ≤ round m d := by
  by_cases eq : n = m
  · exact Nat.le_of_eq (congrArg (round · d) eq)
  have hn := nearest n d hd
  have hm := nearest m d hd
  have lo := (hn.2 _ hm.1).1
  have hi := (hm.2 _ hn.1).1
  by_cases gt : round n d ≤ round m d
  · exact gt
  have := Nat.mul_lt_mul_of_pos_right (units_strict (Nat.lt_of_not_ge gt)) hd
  unfold distance at lo hi
  omega

@[simp] theorem units_zero : units 0 = 0 := rfl

@[simp] theorem round_zero {d : Nat} (hd : 0 < d) : round 0 d = 0 := by
  simpa using round_exact (m := 0) (by decide) hd

theorem round_cancel (n d : Nat) (hd : 0 < d) : round (n * d) d = round n 1 := by
  have dist (m : Nat) : distance (n*d) d m = distance n 1 m * d := by
    simp [distance, Nat.add_mul, Nat.sub_mul]
  apply (round_iff hd).mpr
  have h := nearest n 1 (by decide)
  refine ⟨h.1, ?_⟩
  intro m hm
  obtain ⟨le, tie⟩ := h.2 _ hm
  rw [dist, dist]
  exact ⟨Nat.mul_le_mul_right d le, fun eq => tie (Nat.eq_of_mul_eq_mul_right hd eq)⟩

-- For a binary64 remainder the exact integer result is representable.
-- If the dividend is larger, both operands are multiples of the divisor's
-- spacing, and the remainder requires no more precision than the divisor.
private theorem excess_le {n b : Nat} (h : n ≤ units b) : excess n ≤ shift b := by
  by_cases hn : n = 0
  · subst n; exact Nat.zero_le _
  have hlt : n < 2 ^ (53 + shift b) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right (payload_range b).2.1 (Nat.two_pow_pos _))
  have := (Nat.log2_lt hn).mpr hlt
  unfold excess
  omega

private theorem floor_exact {n : Nat} (h : 2 ^ excess n ∣ n) : units (floorCode n) = n := by
  unfold floorCode
  rw [units_pack _ _ (upper n) (lower n)]
  exact Nat.div_mul_cancel h

theorem exact_below_infinity {n : Nat} (h : 2 ^ excess n ∣ n) (bound : n < units infinity) :
    round n 1 < infinity ∧ units (round n 1) = n := by
  have he := floor_exact h
  have hc : floorCode n < infinity := by
    apply Nat.lt_of_not_ge
    intro ge
    have := units_mono ge
    omega
  have hround := round_exact (Nat.le_of_lt hc) (by decide : 0 < 1)
  rw [he, Nat.mul_one] at hround
  rw [hround]
  exact ⟨hc, he⟩

theorem remainder_exact (a b : Nat) (ha : a ≤ infinity) (hb : b ≠ 0) :
    units (round (units a % units b) 1) = units a % units b := by
  let r := units a % units b
  let k := min (shift a) (shift b)
  have h₁ : 2 ^ k ∣ units a :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.min_le_left ..)) (Nat.dvd_mul_left ..)
  have h₂ : 2 ^ k ∣ units b :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.min_le_right ..)) (Nat.dvd_mul_left ..)
  have h₃ : 2 ^ k ∣ r := (Nat.dvd_mod_iff h₂).mpr h₁
  have hra : r ≤ units a := Nat.mod_le ..
  have hm : excess r ≤ k := by
    have hp : 0 < units b := by
      simpa using units_strict (show 0 < b by omega)
    have hrb := Nat.mod_lt (units a) hp
    exact Nat.le_min.mpr ⟨excess_le hra, excess_le (Nat.le_of_lt hrb)⟩
  have he := floor_exact (n := r) (Nat.dvd_trans (Nat.pow_dvd_pow _ hm) h₃)
  have hc : floorCode r ≤ infinity := by
    by_cases h : floorCode r ≤ infinity
    · exact h
    have lt := units_strict (Nat.lt_of_not_ge h)
    have := units_mono ha
    omega
  have hround := round_exact hc (by decide : 0 < 1)
  rw [he, Nat.mul_one] at hround
  change units (round r 1) = r
  rw [hround, he]

end Rounding
