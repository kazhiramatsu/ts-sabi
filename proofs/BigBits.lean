import Translation

/- ECMA-262 6.1.6.2.2, .9-.10 and .17-.20.  An Int.negSucc n carries
   the complement of n's digits, including the infinite tail of ones.
   No word width, truncation or host shift mask is applied here. -/
namespace JSBigInt

def bit : Int → Nat → Bool
  | .ofNat n, i => n.testBit i
  | .negSucc n, i => !n.testBit i

def complement (x : Int) : Int := ~~~x

def band : Int → Int → Int
  | .ofNat x, .ofNat y => .ofNat (x &&& y)
  | .ofNat x, .negSucc y => .ofNat (x ^^^ (x &&& y))
  | .negSucc x, .ofNat y => .ofNat (y ^^^ (x &&& y))
  | .negSucc x, .negSucc y => .negSucc (x ||| y)

def bor (x y : Int) := complement (band (complement x) (complement y))

def bxor : Int → Int → Int
  | .ofNat x, .ofNat y | .negSucc x, .negSucc y => .ofNat (x ^^^ y)
  | .ofNat x, .negSucc y | .negSucc x, .ofNat y => .negSucc (x ^^^ y)

def shl (x count : Int) : Int :=
  if count < 0 then x >>> count.natAbs else x <<< count.toNat

def shr (x count : Int) := shl x (-count)

theorem complement_spec (x : Int) : complement x = -x - 1 :=
  Int.not_eq_neg_sub_one x

@[simp] theorem bit_complement (x : Int) (i : Nat) :
    bit (complement x) i = !bit x i := by
  cases x <;> simp [bit, complement, Complement.complement, Int.not]

@[simp] theorem bit_band (x y : Int) (i : Nat) :
    bit (band x y) i = (bit x i && bit y i) := by
  cases x <;> cases y <;> simp [band, bit] <;> grind

@[simp] theorem bit_bor (x y : Int) (i : Nat) :
    bit (bor x y) i = (bit x i || bit y i) := by
  simp [bor]

@[simp] theorem bit_bxor (x y : Int) (i : Nat) :
    bit (bxor x y) i = (bit x i ^^ bit y i) := by
  cases x <;> cases y <;> simp [bxor, bit] <;> grind

private theorem opposite (x y : Nat) : ¬ ∀ i, x.testBit i = !y.testBit i := by
  intro h
  have hx : x < 2^(x+y) := Nat.lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := x+y))
  have hy : y < 2^(x+y) := Nat.lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := x+y))
  simpa [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy] using h (x+y)

theorem ext {x y : Int} (h : ∀ i, bit x i = bit y i) : x = y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact congrArg Int.ofNat (Nat.eq_of_testBit_eq h)
    | negSucc b => exact (opposite a b h).elim
  | negSucc a =>
    cases y with
    | ofNat b => exact (opposite b a fun i => (h i).symm).elim
    | negSucc b =>
      apply congrArg Int.negSucc
      apply Nat.eq_of_testBit_eq
      exact fun i => by simpa [bit] using h i

theorem shl_spec (x y : Int) :
    shl x y = if y < 0 then x / 2^y.natAbs else x * 2^y.toNat := by
  simp only [shl, Int.shiftRight_eq_div_pow, Int.shiftLeft_eq, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl]

theorem shr_spec (x y : Int) :
    shr x y = if y < 0 then x * 2^y.natAbs else x / 2^y.toNat := by
  rw [shr, shl_spec]
  split <;> split
  · omega
  · rw [show (-y).natAbs = y.toNat by omega]
  · rw [show (-y).toNat = y.natAbs by omega]
  · have : y = 0 := by omega
    simp [this]

end JSBigInt

namespace Term

@[simp] def shl (x y : Term Int) := binary x y JSBigInt.shl
@[simp] def shr (x y : Term Int) := binary x y JSBigInt.shr

end Term
