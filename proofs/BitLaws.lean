import BigBits
import NumberBits

/- The rules used by the contract tactics are consequences of the bit
   semantics. In particular the cancellation rules quantify both inputs. -/
namespace JSBigInt

@[simp] theorem bit_zero (i : Nat) : bit 0 i = false := by
  change Nat.testBit 0 i = false
  simp

@[simp] theorem complement_twice (x : Int) : complement (complement x) = x := by
  apply ext
  simp

@[simp] theorem band_self (x : Int) : band x x = x := by
  apply ext
  simp

@[simp] theorem bor_self (x : Int) : bor x x = x := by
  apply ext
  simp

@[simp] theorem bxor_self (x : Int) : bxor x x = 0 := by
  apply ext
  simp

@[simp] theorem bxor_twice (x y : Int) : bxor (bxor x y) y = x := by
  apply ext
  intro i
  simp
  <;> grind

@[simp] theorem band_disjoint (x : Int) : band x (complement x) = 0 := by
  apply ext
  simp

@[simp] theorem reassemble (x y : Int) : bor (band x y) (band x (complement y)) = x := by
  apply ext
  intro i
  simp
  <;> grind

@[simp] theorem and_comm (x y : Int) : band x y = band y x := by
  apply ext
  simp [Bool.and_comm]

@[simp] theorem or_comm (x y : Int) : bor x y = bor y x := by
  apply ext
  simp [Bool.or_comm]

@[simp] theorem shr_negative (x n : Int) : shr x (-n) = shl x n := by
  simp [shr]

@[simp] theorem shl_negative (x n : Int) : shl x (-n) = shr x n := rfl

-- The source translator uses Int.neg directly. Normalize it before
-- discharging signs, including a negative exponent in a contract.
@[simp] theorem neg_source (x : Int) : Int.neg x = -x := rfl

@[simp] theorem shl_one (x : Int) : shl x 1 = x * 2 := by simp [shl_spec]

@[simp] theorem shl_zero (x : Int) : shl x 0 = x := by simp [shl_spec]

@[simp] theorem shr_zero (x : Int) : shr x 0 = x := by simp [shr]

@[simp] theorem shr_shl_one (x : Int) : shr (x * 2) 1 = x := by
  simp [shr_spec]
  <;> omega

end JSBigInt

namespace JSNumber
set_option exponentiation.threshold 4096

@[simp] theorem signed_valid (x : BitVec 32) : (signedWord x).Valid := valid_fromBig _
@[simp] theorem unsigned_valid (x : BitVec 32) : (unsignedWord x).Valid := valid_fromBig _

-- The main simplifier unfolds Valid before a fold's state
-- expression has normalized. Keep the closure rules in its raw form.
@[simp] theorem valid_bitNot (x : JSNumber) : (x.bitNot).raw.Valid := signed_valid _
@[simp] theorem valid_bitAnd (x y : JSNumber) : (x.bitAnd y).raw.Valid := signed_valid _
@[simp] theorem valid_bitOr (x y : JSNumber) : (x.bitOr y).raw.Valid := signed_valid _
@[simp] theorem valid_bitXor (x y : JSNumber) : (x.bitXor y).raw.Valid := signed_valid _
@[simp] theorem valid_shl (x y : JSNumber) : (x.shl y).raw.Valid := signed_valid _
@[simp] theorem valid_shr (x y : JSNumber) : (x.shr y).raw.Valid := signed_valid _
@[simp] theorem valid_ushr (x y : JSNumber) : (x.ushr y).raw.Valid := unsigned_valid _

@[simp] theorem word_zero : word (.ord 0) = 0 := by rfl
@[simp] theorem word_nan : word .nan = 0 := by rfl
@[simp] theorem word_negZero : word .negZero = 0 := by rfl
@[simp] theorem shift_zero : shiftCount (.ord 0) = 0 := by rfl
@[simp] theorem shift_32 : shiftCount (.ord 0x4040000000000000) = 0 := by rfl

@[simp] theorem bitNot_twice (x : JSNumber) : x.bitNot.bitNot = signedWord x.word := by
  simp [bitNot, BitVec.not_not]

@[simp] theorem bitOr_zero (x : JSNumber) : x.bitOr (.ord 0) = signedWord x.word := by
  simp [bitOr]

@[simp] theorem bitAnd_self (x : JSNumber) : x.bitAnd x = signedWord x.word := by
  simp [bitAnd]

@[simp] theorem bitXor_twice (x y : JSNumber) : (x.bitXor y).bitXor y = signedWord x.word := by
  simp [bitXor, BitVec.xor_assoc]

@[simp] theorem shl_zero (x : JSNumber) : x.shl (.ord 0) = signedWord x.word := by
  simp [shl]
@[simp] theorem shr_zero (x : JSNumber) : x.shr (.ord 0) = signedWord x.word := by
  simp [shr]
@[simp] theorem ushr_zero (x : JSNumber) : x.ushr (.ord 0) = unsignedWord x.word := by
  simp [ushr]
@[simp] theorem ushr_32 (x : JSNumber) :
    x.ushr (.ord 0x4040000000000000) = unsignedWord x.word := by
  simp [ushr]

end JSNumber
