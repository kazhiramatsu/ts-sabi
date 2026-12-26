import ScalarCallbacks
import LengthComparison

/- Index variables can be used as numbers or as bracket keys. These
   interpretations agree on every callback invoked on a native array. -/
namespace Source.Scalar
variable {e : Element} {xs : List e.carrier} {x : e.carrier} {i : Nat}

theorem Element.callback_index (valid : e.accepts xs) (atIndex : (x, i) ∈ xs.zipIdx) :
    xs[i]? = some x ∧ (JSNumber.fromBig i).Valid ∧
      (JSNumber.fromBig i).index? = some i ∧
      (JSNumber.fromBig i).toBig? = some (Int.ofNat i) := by
  have item : xs[i]? = some x := List.mem_zipIdx_iff_getElem?.mp atIndex
  have len := e.bounded xs valid
  have hi := (List.getElem?_eq_some_iff.mp item).choose
  have bound : i < 2 ^ 53 := by unfold NativeArray.limit at len; omega
  exact ⟨item, JSNumber.valid_fromBig _, JSNumber.length_index i (Nat.le_of_lt bound),
    JSNumber.length_conversion i bound⟩

theorem Element.callback_key {α : Type} [Inhabited α]
    (valid : e.accepts xs) (atIndex : (x, i) ∈ xs.zipIdx) (other : Term (List α)) :
    (Term.byNumber other (Term.ret (JSNumber.fromBig i))).out =
      (Term.atIndex other i).out := by
  have item : xs[i]? = some x := (Element.callback_index valid atIndex).1
  have len := e.bounded xs valid
  have hi := (List.getElem?_eq_some_iff.mp item).choose
  apply Term.literal_index
  unfold NativeArray.limit at len
  omega

end Source.Scalar


namespace JSNumber

theorem callback_integer (i : Nat) (h : i < 4294967296) :
    (fromBig (i : Int)).isInteger = true :=
  integer_fromBig _ (by omega)

theorem callback_asInt (i : Nat) (h : i < 4294967296) :
    (fromBig (i : Int)).asInt = (i : Int) :=
  asInt_fromBig _ (by omega)

end JSNumber

namespace Outcome
variable {α β : Type}

theorem mapped_length (f : α → Nat → Outcome β) (xs : List α) :
    (mapIndexed f xs).value.length = xs.length := by simp

theorem mapped_lookup (f : α → Nat → Outcome β) (xs : List α) (i : Nat) (h : i < xs.length) :
    (mapIndexed f xs).value[i]? = some (f xs[i] i).value := by
  simp [List.getElem?_eq_getElem h]

theorem mapped_at (f : α → Nat → Outcome β) (xs : List α) (i : Nat)
    (h : i < (mapIndexed f xs).value.length) :
    (mapIndexed f xs).value[i] =
      (f (getElem xs i (by rw [mapped_length] at h; exact h)) i).value := by
  simp

end Outcome


theorem Term.toBig_ret (n : JSNumber) (i : Int) (conv : n.toBig? = some i) :
    (Term.toBig (Term.ret n)).execute = (Term.ret i).execute := by
  change _ = Except.ok i
  apply (Outcome.observe_ok _ _).mpr
  rw [Term.toBig_out, Term.ret_out, Outcome.run_bind]
  exact conv

-- The direct source interpreter can use the integer index in BigInt(i)
-- without constructing and decoding an intermediate binary64 value.
theorem Source.Scalar.Element.callback_bigint {e : Source.Scalar.Element} {xs : List e.carrier}
    {x : e.carrier} {i : Nat} (valid : e.accepts xs) (atIndex : (x, i) ∈ xs.zipIdx) :
    (Term.toBig (Term.ret (JSNumber.fromBig i))).execute =
      (Term.ret (Int.ofNat i)).execute := by
  exact Term.toBig_ret _ _ (Source.Scalar.Element.callback_index valid atIndex).2.2.2
