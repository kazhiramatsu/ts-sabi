import ValueClosure

/- The caller can forget the static signature after checking a call.
   Every stored number still has a binary64 representation. Every array
   or string length still round-trips through Number and BigInt, including
   strings stored in the fields of a record inside an array. -/
namespace Primitive.Value

def Native : Value → Prop
  | .num x => ∃ bits : Binary64, bits.value = x
  | .str s => s.length < JSText.limit ∧
      (JSNumber.fromBig s.length).toBig? = some (Int.ofNat s.length)
  | _ => True

theorem native_iff (x : Value) : x.Native ↔ x.Valid := by
  cases x with
  | str s =>
    exact ⟨fun h => h.1, fun h => ⟨h, JSText.length_exact s h⟩⟩
  | num x => exact (Binary64.represents_iff x).symm
  | _ => exact Iff.rfl

end Primitive.Value

namespace Source.Scalar
open Primitive

def Element.values : (e : Element) → e.carrier → List Value
  | .bool, x => [.bool x]
  | .big, x => [.big x]
  | .str, x => [.str x]
  | .num, x => [.num x]
  | .record s, x => (s.view x).map Prod.snd

theorem Schema.native_iff (s : Schema) (v : s.Payload) :
    (∀ a ∈ (s.view v).map Prod.snd, a.Native) ↔ s.Valid v := by
  simp only [Schema.Valid, Value.native_iff, List.mem_map]
  constructor
  · exact fun h p hp => h _ ⟨p, hp, rfl⟩
  · rintro h a ⟨p, hp, rfl⟩
    exact h p hp

theorem Element.native_iff (e : Element) (x : e.carrier) :
    (∀ a ∈ e.values x, a.Native) ↔ e.validItem x := by
  cases e with
  | record s => exact s.native_iff _
  | _ => simp [values, validItem, Value.native_iff]

def Datum.values : Datum → List Value
  | .bool x => [.bool x]
  | .big x => [.big x]
  | .str x => [.str x]
  | .num x => [.num x]
  | .union x => [x]
  | .record s v => (s.view v).map Prod.snd
  | .array e xs => xs.flatMap e.values

def Datum.LengthExact : Datum → Prop
  | .array _ xs => xs.length < NativeArray.limit ∧
      (JSNumber.fromBig xs.length).toBig? = some (Int.ofNat xs.length)
  | _ => True

def Datum.Native (d : Datum) : Prop := d.LengthExact ∧ ∀ a ∈ d.values, a.Native

theorem Datum.native_array (e : Element) (xs : List e.carrier) :
    (Datum.array e xs).Native ↔ e.accepts xs := by
  rw [Native, LengthExact, values, Element.accepts_iff]
  constructor
  · rintro ⟨⟨size, _⟩, valid⟩
    refine ⟨size, fun x hx => (e.native_iff x).mp ?_⟩
    exact fun a ha => valid a (List.mem_flatMap.mpr ⟨x, hx, ha⟩)
  · rintro ⟨size, valid⟩
    refine ⟨⟨size, NativeArray.length_exact xs (decide_eq_true size)⟩, ?_⟩
    intro a ha
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp ha
    exact (e.native_iff x).mpr (valid x hx) a h

theorem Datum.native_record (s : Schema) (x : s.Payload) :
    (Datum.record s x).Native ↔ s.Valid x := by
  change (True ∧ ∀ a ∈ (s.view x).map Prod.snd, a.Native) ↔ _
  rw [true_and]
  exact s.native_iff x

variable {ps : List Kind} {args : List Datum} {k : Kind}
    {text : List Nat} {ds : List Coverage.Decl} {i j : Nat}

theorem Datum.native_union (v : Value) : (Datum.union v).Native ↔ v.Valid := by
  simp [Datum.Native, Datum.LengthExact, Datum.values, Value.native_iff]

theorem Datum.native_str (s : JSText.Units) : (Datum.str s).Native ↔ JSText.Valid s := by
  simp [Datum.Native, Datum.LengthExact, Datum.values, Value.native_iff]

theorem Datum.native_num (x : JSNumber) : (Datum.num x).Native ↔ x.Valid := by
  simp [Datum.Native, Datum.LengthExact, Datum.values, Value.native_iff]

theorem Inputs.native (h : Inputs ps args) : ∀ d ∈ args, d.Native := by
  induction h with
  | nil => simp
  | array _ valid _ ih => exact List.forall_mem_cons.mpr ⟨(Datum.native_array _ _).mpr valid, ih⟩
  | record _ valid _ ih => exact List.forall_mem_cons.mpr ⟨(Datum.native_record _ _).mpr valid, ih⟩
  | str _ valid _ ih => exact List.forall_mem_cons.mpr ⟨(Datum.native_str _).mpr valid, ih⟩
  | num _ valid _ ih => exact List.forall_mem_cons.mpr ⟨(Datum.native_num _).mpr valid, ih⟩
  | @labels _ _ labels x valid _ ih =>
    exact List.forall_mem_cons.mpr ⟨(Datum.native_str _).mpr (labels.bounded x valid), ih⟩
  | union _ valid _ ih => exact List.forall_mem_cons.mpr ⟨(Datum.native_union _).mpr valid.1, ih⟩
  | bool _ _ ih | big _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    simp [Datum.Native, Datum.LengthExact, Datum.values, Value.native_iff]

theorem TypedTotal.native (typed : TypedTotal text ds i j)
    (sig : signatureOf text ds i = some (ps, k)) (valid : Inputs ps args) :
    ∃ v, Returns text ds i j args v ∧ (∀ d ∈ args ++ [v], d.Native) ∧
      ∀ w, invoke text ds i args = some (.ok w) → v = w := by
  obtain ⟨_, _, body, _, _, law⟩ := typed
  rw [sig] at body
  cases body
  obtain ⟨v, ok, _, all, unique⟩ := law args valid
  exact ⟨v, ok, all.native, unique⟩

end Source.Scalar
