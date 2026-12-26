import RecordProjection
import RecordIntersection
import ScalarLabels

namespace Source.Scalar
open Structural

def fieldCode : Field → List Nat
  | .text => [0]
  | .number => [1]
  | .big => [2]
  | .boolean => [3]
  | .label s => 4 :: s.val.map UInt16.toNat
  | .flag b => [5, b.toNat]

def decodeField : List Nat → Option Field
  | [0] => some .text
  | [1] => some .number
  | [2] => some .big
  | [3] => some .boolean
  | 4 :: xs => (JSText.literal? (xs.map UInt16.ofNat)).map .label
  | [5,n] => some (.flag (n == 1))
  | _ => none

theorem restore_units (xs : List UInt16) :
    (xs.map UInt16.toNat).map UInt16.ofNat = xs := by
  induction xs <;> simp_all

theorem decode_field (x : Field) : decodeField (fieldCode x) = some x := by
  cases x with
  | flag b => cases b <;> rfl
  | label => rw [fieldCode, decodeField, restore_units, JSText.literal_value]; rfl
  | _ => rfl

def propertyCode (p : Key × Field) :=
  p.1.length :: (p.1.map UInt16.toNat ++ fieldCode p.2)

def decodeProperty : List Nat → Option (Key × Field)
  | n :: cs => (decodeField (cs.drop n)).map (fun t => ((cs.take n).map UInt16.ofNat, t))
  | _ => none

theorem decode_property (p : Key × Field) : decodeProperty (propertyCode p) = some p := by
  obtain ⟨name, t⟩ := p
  have len := List.length_map (f := UInt16.toNat) (as := name)
  simp only [propertyCode, decodeProperty]
  rw [← len, List.drop_left, List.take_left, restore_units, decode_field]
  rfl

def rowCode (r : Shape) := pack (r.map propertyCode)

def decodeRow (xs : List Nat) : Option Shape := do
  (← unpackAll xs).mapM decodeProperty

private theorem restore_list {α β : Type} (enc : α → β) (dec : β → Option α)
    (ok : ∀ x, dec (enc x) = some x) (xs : List α) :
    (xs.map enc).mapM dec = some xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.mapM_cons, ok, ih]; rfl

theorem decode_row (r : Shape) : decodeRow (rowCode r) = some r := by
  unfold rowCode decodeRow
  rw [unpackAll_pack]
  exact restore_list _ _ decode_property _

def Schema.encode (s : Schema) := pack (s.rows.map rowCode)
def Schema.decode (xs : List Nat) : Option Schema := do
  ofRows (← (← unpackAll xs).mapM decodeRow)

theorem Schema.decode_encode (s : Schema) : decode s.encode = some s := by
  unfold encode decode
  rw [unpackAll_pack]
  change ((s.rows.map rowCode).mapM decodeRow).bind ofRows = _
  rw [restore_list _ _ decode_row]
  exact ofRows_rows _

private def primitiveField : Item → Option Field
  | .quoted raw => ((Source.decode raw).bind JSText.literal?).map .label
  | .word name =>
    if name == letters "true" then some (.flag true)
    else if name == letters "false" then some (.flag false)
    else if name == letters "bigint" then some .big
    else if name == letters "boolean" then some .boolean
    else if name == letters "number" then some .number
    else if name == letters "string" then some .text
    else none
  | _ => none

private def properties : List Item → Option (List (List Nat × Field))
  | [] => some []
  | .punct 59 :: rest | .punct 44 :: rest => properties rest
  | .word modifier :: .word k :: .punct 58 :: t :: rest => do
    guard (modifier == letters "readonly")
    some ((k, ← primitiveField t) :: (← properties rest))
  | .word k :: .punct 58 :: t :: rest => do
    some ((k, ← primitiveField t) :: (← properties rest))
  | _ => none

def fieldKey (xs : List Nat) : Key := xs.flatMap codeUnits

def readRow : List Item → Option Shape
  | [.group 123 fields] => do
    let ps ← properties fields
    guard (!ps.isEmpty)
    let sorted := sortBy (fun a b => decide (a.1 ≤ b.1)) ps
    let row := sorted.map fun p => (fieldKey p.1, p.2)
    guard (row.map Prod.fst).Nodup
    some row
  | _ => none

private def dropSeparator (code : Nat) (ts : List Item) : List Item :=
  if ts.head?.any (Item.atCode code) then ts.tail else ts

-- Intersection binds more tightly than union. Grouping and alias expansion
-- recurse on syntactic fuel, while both chains consume their whole input.
def readRows (resolve : List Nat → Option (List Item)) : Nat → List Item → Option (List Shape)
  | 0, _ => none
  | fuel + 1, ts =>
    let atom : List Item → Option (List Shape) := fun xs =>
      match xs with
      | [.word name] => (resolve name).bind (readRows resolve fuel)
      | [.group 40 inner] => readRows resolve fuel inner
      | _ => (readRow xs).map List.singleton
    let inter := fun xs => chain (Item.atCode 38) atom Meet.intersect (dropSeparator 38 xs)
    chain (Item.atCode 124) inter List.append (dropSeparator 124 ts)

def readSchema (resolve : List Nat → Option (List Item)) (fuel : Nat) (ts : List Item) :
    Option Schema := do
  let rows ← readRows resolve fuel ts
  let s ← Schema.ofRows rows
  guard (s.distinct && s.exclusive)
  some s

end Source.Scalar
