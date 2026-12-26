import RegExpAlphabet

namespace ECMA.RegExp
open JSText

/- A u pattern sees Unicode code points, while the string and the
   counterexample length always use UTF-16. Lone surrogates are retained. -/
def highSurrogate (h : Nat) : Bool := decide (0xd800 ≤ h ∧ h < 0xdc00)
def lowSurrogate (l : Nat) : Bool := decide (0xdc00 ≤ l ∧ l < 0xe000)

def combine (h l : Nat) : Nat :=
  0x10000 + (h - 0xd800) * 1024 + (l - 0xdc00)

def decode (unicode : Bool) : Units → Codes
  | [] => []
  | [u] => [u.toNat]
  | u :: v :: xs =>
      if unicode && highSurrogate u.toNat && lowSurrogate v.toNat then
        combine u.toNat v.toNat :: decode unicode xs
      else u.toNat :: decode unicode (v :: xs)

theorem decode_plain (xs : Units) : decode false xs = xs.map UInt16.toNat := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
      cases xs with
      | nil => rfl
      | cons v vs => simp [decode, ih]

theorem combine_covers (h l : Nat) (high : highSurrogate h = true) (low : lowSurrogate l = true) :
    0x10000 ≤ combine h l ∧ combine h l < 0x110000 := by
  simp only [highSurrogate, lowSurrogate, decide_eq_true_iff] at high low
  unfold combine
  omega

def leadingUnit (c : Nat) : Nat := 0xd800 + (c - 0x10000) / 1024

def trailingUnit (c : Nat) : Nat := 0xdc00 + (c - 0x10000) % 1024

theorem leading_high (c : Nat) (hi : c < 0x110000) :
    highSurrogate (leadingUnit c) = true := by
  rw [highSurrogate, decide_eq_true_iff, leadingUnit]
  omega

theorem trailing_low (c : Nat) : lowSurrogate (trailingUnit c) = true := by
  rw [lowSurrogate, decide_eq_true_iff, trailingUnit]
  omega

theorem combine_surrogates (c : Nat) (lo : 0x10000 ≤ c) :
    combine (leadingUnit c) (trailingUnit c) = c := by
  have x : leadingUnit c - 0xd800 = (c - 0x10000) / 1024 := Nat.add_sub_cancel_left _ _
  have y : trailingUnit c - 0xdc00 = (c - 0x10000) % 1024 := Nat.add_sub_cancel_left _ _
  unfold combine
  rw [x, y, Nat.add_assoc, Nat.mul_comm, Nat.add_comm (1024 * _)]
  exact Eq.trans (congrArg (0x10000 + ·) (Nat.mod_add_div (c - 0x10000) 1024))
    (Nat.add_sub_of_le lo)

/- A character boundary k also induces boundaries on each half of a pair.
   The extra successor isolates the one high-surrogate row that can
   straddle k. Keeping k itself handles unpaired surrogates and BMP units. -/
def project (k : Nat) : List Nat :=
  if k < 0x10000 then [k] else
    let h := 0xd800 + (k - 0x10000) / 1024
    let l := 0xdc00 + (k - 0x10000) % 1024
    [k,h,h+1,l]

def utfCuts (cuts : List Nat) : List Nat :=
  0xd800 :: 0xdc00 :: 0xe000 :: cuts.flatMap project

variable {a b u v : Nat} {cuts : List Nat}

theorem SameCell.high (same : SameCell u v (utfCuts cuts)) :
    highSurrogate u = highSurrogate v := by
  have lo := same 0xd800 (by simp [utfCuts])
  have hi := same 0xdc00 (by simp [utfCuts])
  simp only [highSurrogate, decide_eq_decide]
  omega

theorem SameCell.low (same : SameCell u v (utfCuts cuts)) :
    lowSurrogate u = lowSurrogate v := by
  have lo := same 0xdc00 (by simp [utfCuts])
  have hi := same 0xe000 (by simp [utfCuts])
  simp only [lowSurrogate, decide_eq_decide]
  omega

theorem SameCell.projection (same : SameCell u v (utfCuts cuts)) (k : Nat) (mem : k ∈ cuts) :
    SameCell u v (project k) := by
  intro n h
  exact same n (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨k, mem, h⟩))))

theorem SameCell.bmp (same : SameCell u v (utfCuts cuts)) : SameCell u v cuts := by
  intro k h
  apply same.projection k h
  unfold project
  split <;> simp

theorem SameCell.combined (high : SameCell a b (utfCuts cuts))
    (low : SameCell u v (utfCuts cuts)) (ha : highSurrogate a = true)
    (hu : lowSurrogate u = true) : SameCell (combine a u) (combine b v) cuts := by
  have hb := high.high ▸ ha
  have hv := low.low ▸ hu
  simp only [highSurrogate, lowSurrogate, decide_eq_true_iff] at ha hb hu hv
  intro k mem
  unfold combine
  by_cases below : k < 0x10000
  · omega
  · have hs := high.projection k mem
    have ls := low.projection k mem
    rw [project, ite_eq_right below] at hs ls
    have first := hs (0xd800 + (k - 0x10000) / 1024) (by simp)
    have last := hs (0xd800 + (k - 0x10000) / 1024 + 1) (by simp)
    have trail := ls (0xdc00 + (k - 0x10000) % 1024) (by simp)
    omega

end ECMA.RegExp
