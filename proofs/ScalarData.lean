import ScalarDomain
import NativeArray
import RecordSchema

/- Array elements keep their types. For example no success proof can use
   an invalid binary64 rank as an element of a number[] input. The length
   bound is the JavaScript array limit, independent of the search budget. -/
namespace Source.Scalar
open Primitive

inductive Element where
  | bool | big | str | num
  | record (schema : Schema)
  deriving DecidableEq

abbrev Element.carrier : Element → Type
  | .bool => Bool
  | .big => Int
  | .str => List UInt16
  | .num => JSNumber
  | .record s => s.Payload

instance (e : Element) : Inhabited e.carrier := by
  cases e <;> unfold Element.carrier <;> infer_instance

def Element.accepts : (e : Element) → List e.carrier → Prop
  | .str, xs => xs.length < NativeArray.limit ∧ ∀ x ∈ xs, JSText.Valid x
  | .num, xs => xs.length < NativeArray.limit ∧ ∀ x ∈ xs, JSNumber.Valid x
  | .record s, xs => xs.length < NativeArray.limit ∧ ∀ x ∈ xs, s.Valid x
  | _, xs => xs.length < NativeArray.limit

instance (e : Element) (xs : List e.carrier) : Decidable (e.accepts xs) := by
  cases e with
  | str =>
    change List JSText.Units at xs
    exact inferInstanceAs (Decidable (xs.length < NativeArray.limit ∧ ∀ x ∈ xs, JSText.Valid x))
  | num =>
    change List JSNumber at xs
    exact inferInstanceAs (Decidable (xs.length < NativeArray.limit ∧ ∀ x ∈ xs, x.Valid))
  | record s =>
    change List s.Payload at xs
    exact inferInstanceAs (Decidable (xs.length < NativeArray.limit ∧ ∀ x ∈ xs, s.Valid x))
  | _ => exact inferInstanceAs (Decidable (xs.length < NativeArray.limit))

theorem Element.empty (e : Element) : e.accepts [] := by
  cases e <;> simp [accepts, NativeArray.limit]

theorem Element.bounded (e : Element) (xs : List e.carrier) (h : e.accepts xs) :
    xs.length < NativeArray.limit := by
  cases e <;> simp_all [accepts]

inductive Datum where
  | bool (b : Bool)
  | big (z : Int)
  | str (s : List UInt16)
  | num (x : JSNumber)
  | union (v : Value)
  | array (e : Element) (xs : List e.carrier)
  | record (s : Schema) (value : s.Payload)

end Source.Scalar
