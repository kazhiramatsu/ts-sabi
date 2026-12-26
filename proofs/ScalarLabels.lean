import ScalarData

/- A length prefix lets a syntax witness carry nested, possibly empty
   strings without granting the search pass any ability to emit Lean. -/
namespace Source.Scalar

def pack : List (List Nat) → List Nat
  | [] => []
  | part :: rest => part.length :: (part ++ pack rest)

def unpack : Nat → List Nat → Option (List (List Nat))
  | _, [] => some []
  | 0, _ => none
  | fuel+1, n :: xs => do
    guard (n ≤ xs.length)
    some (xs.take n :: (← unpack fuel (xs.drop n)))

theorem unpack_pack (parts : List (List Nat)) (fuel : Nat) (enough : parts.length ≤ fuel) :
    unpack fuel (pack parts) = some parts := by
  induction parts generalizing fuel with
  | nil => simp [pack, unpack]
  | cons p ps ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      rw [pack, unpack]
      have h := ih n (by simpa using enough)
      simp [guard, h]

theorem pack_length (parts : List (List Nat)) : parts.length ≤ (pack parts).length := by
  induction parts with
  | nil => simp [pack]
  | cons p ps ih =>
    simp only [List.length_cons, pack, List.length_append]
    omega

def unpackAll (xs : List Nat) := unpack xs.length xs

theorem unpackAll_pack (parts : List (List Nat)) : unpackAll (pack parts) = some parts :=
  unpack_pack parts _ (pack_length parts)

structure Labels where
  first : List UInt16
  rest : List (List UInt16)
  bounded : ∀ s ∈ first :: rest, JSText.Valid s
  deriving DecidableEq

def Labels.values (d : Labels) := d.first :: d.rest

def Labels.ofList : List (List UInt16) → Option Labels
  | [] => none
  | x :: xs => if h : ∀ s ∈ x :: xs, JSText.Valid s then some ⟨x, xs, h⟩ else none

theorem Labels.read_iff {xs : List (List UInt16)} {d : Labels} :
    ofList xs = some d ↔ xs = d.values := by
  constructor
  · intro h
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [ofList] at h
      split at h <;> cases h
      rfl
  · rintro rfl
    cases d with
    | mk first rest bounded =>
      rw [values, ofList, dite_eq_left bounded]

def Labels.encode (d : Labels) := pack (d.values.map (List.map UInt16.toNat))

def Labels.decode (xs : List Nat) : Option Labels := do
  ofList ((← unpackAll xs).map (List.map UInt16.ofNat))

theorem Labels.decode_encode (d : Labels) : decode d.encode = some d := by
  have restore (s : List UInt16) : (s.map UInt16.toNat).map UInt16.ofNat = s := by
    induction s <;> simp_all
  simp only [decode, encode, unpackAll_pack]
  change ofList ((d.values.map (List.map UInt16.toNat)).map (List.map UInt16.ofNat)) = some d
  apply read_iff.mpr
  rw [List.map_map]
  have eq : List.map UInt16.ofNat ∘ List.map UInt16.toNat = id := funext restore
  rw [eq, List.map_id]

-- Structural recursion keeps the sorting computation reducible in the
-- kernel, including when this code is embedded in a standalone certificate.
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

def sortBy {α : Type} (le : α → α → Bool) (xs : List α) := xs.foldr (insertBy le) []

theorem insertBy_perm {α : Type} (le : α → α → Bool) (x : α) (xs : List α) :
    (insertBy le x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [insertBy]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)

theorem sortBy_perm {α : Type} (le : α → α → Bool) (xs : List α) :
    (sortBy le xs).Perm xs := by
  induction xs with
  | nil => exact .refl []
  | cons x xs ih => exact (insertBy_perm le x (sortBy le xs)).trans (ih.cons x)

def Labels.canonical (xs : List (List UInt16)) :=
  ofList (sortBy (fun x y => decide (x ≤ y)) xs.eraseDups)

theorem Labels.canonical_mem {xs : List (List UInt16)} {d : Labels}
    (h : canonical xs = some d) (s : List UInt16) :
    s ∈ d.values ↔ s ∈ xs := by
  rw [← read_iff.mp h, (sortBy_perm _ _).mem_iff]
  simp

private def labelParts : Nat → List Item → Option (List (List UInt16))
  | 0, _ => none
  | fuel + 1, ts => do
    let ts := if ts.head?.any (Item.atCode 124) then ts.tail else ts
    let parts := ts.splitOnP (Item.atCode 124)
    let labels ← parts.mapM fun part => match part with
      | [.quoted raw] => (Source.decode raw).map (fun s => [s])
      | [.group 40 nested] => labelParts fuel nested
      | _ => none
    some labels.flatten

def readLabels (fuel : Nat) (ts : List Item) : Option Labels :=
  (labelParts fuel ts).bind Labels.canonical

end Source.Scalar
