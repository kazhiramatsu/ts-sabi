import EcmaReduce
import LengthComparison
import TextUnit
import TextSearch
import ScalarOptional

/- Bridge exact string lengths to the independent numeric rules. These
   equalities require only the ECMAScript bound, including the end position
   of an empty substring. No assumption about physical memory is needed. -/
namespace ECMA.Eval.Symbolic
open Source.Scalar

theorem optional_index (s : JSText.Units) (x : JSNumber) :
    unitAtIndex? s x =
      if x.inBounds s.length then some [s[x.ordinal]?.getD default] else none := by
  unfold unitAtIndex?
  rw [← Outcome.run_lookup]
  by_cases hit : x.inBounds s.length = true <;>
    simp [Outcome.lookup, Outcome.run, JSText.unit, -JSNumber.inBounds, hit]

theorem text_position (s : JSText.Units) (valid : JSText.Valid s) (k : Offset) :
    (JSNumber.fromBig (Offset.absolute s.length k)).isInteger = true ∧
    (JSNumber.fromBig (Offset.absolute s.length k)).asInt = (Offset.absolute s.length k : Int) := by
  have h : ((Offset.absolute s.length k : Int)).natAbs ≤ 2 ^ 53 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Offset.absolute_le ..) valid)
  exact ⟨JSNumber.integer_fromBig _ h, JSNumber.asInt_fromBig _ h⟩

theorem length_eq (s : JSText.Units) (valid : JSText.Valid s) (x : JSNumber) :
    x.raw.eq (JSNumber.fromBig s.length).raw = x.equalLength s.length :=
  (Source.Scalar.Binary.length_number x s.length (Nat.le_of_lt valid) .eq).symm

theorem length_eq_rev (s : JSText.Units) (valid : JSText.Valid s) (x : JSNumber) :
    (JSNumber.fromBig s.length).raw.eq x.raw = x.equalLength s.length := by
  rw [← length_eq s valid x]
  cases x.raw <;> cases (JSNumber.fromBig s.length).raw <;> simp [JSNum.eq, Bool.beq_eq_decide_eq, eq_comm]

theorem length_le (s : JSText.Units) (valid : JSText.Valid s) (x : JSNumber) :
    (JSNumber.fromBig s.length).raw.le x.raw = (!x.isNaN && !(x.before s.length)) :=
  (Binary.length_number x s.length (Nat.le_of_lt valid) .ge).symm

theorem length_gt (s : JSText.Units) (valid : JSText.Valid s) (x : JSNumber) :
    x.raw.lt (JSNumber.fromBig s.length).raw = x.before s.length :=
  (Binary.length_number x s.length (Nat.le_of_lt valid) .lt).symm

theorem length_le_ord (s : JSText.Units) (valid : JSText.Valid s) (r : Int) :
    (JSNumber.fromBig s.length).raw.le (.ord r) = (!(JSNumber.ord r).before s.length) := by
  exact length_le s valid (.ord r)

theorem length_gt_ord (s : JSText.Units) (valid : JSText.Valid s) (r : Int) :
    (JSNum.ord r).lt (JSNumber.fromBig s.length).raw = (JSNumber.ord r).before s.length :=
  length_gt s valid (.ord r)

theorem sizes_ge (x y : JSText.Units) (vx : JSText.Valid x) (vy : JSText.Valid y) :
    (JSNumber.fromBig y.length).raw.le (JSNumber.fromBig x.length).raw = decide (y.length ≤ x.length) :=
  (Binary.length_length x.length y.length (Nat.le_of_lt vx) (Nat.le_of_lt vy) .ge).symm

theorem two_units_fit (s t : JSText.Units) (x y : JSNumber) :
    (JSText.charAt s x).length + (JSText.charAt t y).length < 9007199254740992 := by
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (JSText.charAt_length ..) (JSText.charAt_length ..)) (by decide)

-- Canonical numeric literals used by index and length predicates.
theorem zero_ordinal : (JSNumber.ord 0).ordinal = 0 := by decide +kernel

theorem zero_isInteger : (JSNumber.ord 0).isInteger = true := by decide +kernel

theorem zero_before (length : Nat) :
    (JSNumber.ord 0).before length = decide (0 < length) := by
  simp [JSNumber.before, zero_ordinal]

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 5000 in
theorem one_length : (JSNumber.fromBig 1).raw = .ord 4607182418800017408 := by rfl'

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8000 in
theorem length_is_one (s : JSText.Units) (h : JSText.Valid s) :
    (JSNumber.fromBig s.length).raw.eq (.ord 4607182418800017408) = decide (1 = s.length) := by
  have q : (JSNumber.fromBig s.length).raw.eq (JSNumber.fromBig 1).raw = decide (s.length = 1) :=
    (Source.Scalar.Binary.length_length s.length 1 (Nat.le_of_lt h) (by decide) .eq).symm
  rw [one_length] at q
  refine q.trans ?_
  simp only [eq_comm (a := s.length)]

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8000 in
theorem one_ordinal : (JSNumber.ord 4607182418800017408).ordinal = 1 := by decide +kernel

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8000 in
theorem one_isInteger : (JSNumber.ord 4607182418800017408).isInteger = true := by decide +kernel

theorem one_before (length : Nat) :
    (JSNumber.ord 4607182418800017408).before length = decide (1 < length) := by
  simp [JSNumber.before, one_ordinal, show 4607182418800017408 < Rounding.infinity by decide]

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8000 in
theorem zero_length : JSNumber.fromBig 0 = .ord 0 := by rfl'

theorem length_is_zero (s : JSText.Units) (h : JSText.Valid s) :
    (JSNumber.fromBig s.length).raw.eq (.ord 0) = decide (0 = s.length) := by
  have q : (JSNumber.fromBig s.length).raw.eq (JSNumber.fromBig 0).raw = decide (s.length = 0) :=
    (Binary.length_length s.length 0 (Nat.le_of_lt h) (by decide) .eq).symm
  rw [show (JSNumber.fromBig 0).raw = .ord 0 by rw [zero_length]; rfl] at q
  refine q.trans ?_
  simp only [eq_comm (a := s.length)]

theorem lt_zero_ord (r : Int) :
    (JSNum.ord r).lt (.ord 0) = decide (r < 0) := rfl

end ECMA.Eval.Symbolic
