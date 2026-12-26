import Conversion

/- ECMA-262 7.1.6 and 7.1.7. Conversion to a 32-bit word discards the
   fractional part towards zero. Infinities and NaN contribute zero.
   The mathematical integer is reduced modulo 2^32 only afterwards. -/
namespace JSNumber

def integerForBits (x : JSNumber) : Int := if x.isFinite then x.asInt else 0

def word (x : JSNumber) : BitVec 32 := BitVec.ofInt 32 x.integerForBits

def signedWord (w : BitVec 32) : JSNumber := .fromBig w.toInt
def unsignedWord (w : BitVec 32) : JSNumber := .fromBig w.toNat

def shiftCount (x : JSNumber) := x.word.toNat % 32
def bitNot (x : JSNumber) := signedWord (~~~x.word)
def bitAnd (x y : JSNumber) := signedWord (x.word &&& y.word)
def bitOr (x y : JSNumber) := signedWord (x.word ||| y.word)
def bitXor (x y : JSNumber) := signedWord (x.word ^^^ y.word)
def shl (x y : JSNumber) := signedWord (x.word <<< y.shiftCount)
def shr (x y : JSNumber) := signedWord (x.word.sshiftRight y.shiftCount)
def ushr (x y : JSNumber) := unsignedWord (x.word >>> y.shiftCount)

theorem uint32 (x : JSNumber) :
    x.word.toNat = (x.integerForBits % 4294967296).toNat := BitVec.toNat_ofInt _

theorem int32 (x : JSNumber) :
    x.word.toInt = if x.word.toNat < 2147483648 then (x.word.toNat : Int)
      else (x.word.toNat : Int) - 4294967296 := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

theorem count_lt (x : JSNumber) : x.shiftCount < 32 := Nat.mod_lt _ (by decide)

theorem signed_exact (w : BitVec 32) : (signedWord w).ExactInteger w.toInt := by
  have lo := w.le_toInt
  have hi : w.toInt ≤ 2^31 - 1 := BitVec.toInt_le
  apply fromBig_exact
  omega

theorem unsigned_exact (w : BitVec 32) : (unsignedWord w).ExactInteger w.toNat := by
  have hi := w.isLt
  apply fromBig_exact
  omega

theorem integerForBits_exact {x : JSNumber} {z : Int} (h : x.ExactInteger z) :
    x.integerForBits = z := by
  have exact := exact_unique (integer_exact _ (exact_integer h)) h
  obtain ⟨r, hr, bound, _⟩ := h
  simp [integerForBits, isFinite, hr, bound, exact]

@[simp] theorem word_signed (w : BitVec 32) : (signedWord w).word = w := by
  rw [word, integerForBits_exact (signed_exact w), BitVec.ofInt_toInt]

@[simp] theorem word_unsigned (w : BitVec 32) : (unsignedWord w).word = w := by
  rw [word, integerForBits_exact (unsigned_exact w)]
  simp

theorem shift_result (x y : JSNumber) :
    (x.shl y).ExactInteger (x.word <<< y.shiftCount).toInt ∧
    (x.shr y).ExactInteger (x.word.sshiftRight y.shiftCount).toInt ∧
    (x.ushr y).ExactInteger (x.word >>> y.shiftCount).toNat :=
  ⟨signed_exact _, signed_exact _, unsigned_exact _⟩

end JSNumber
