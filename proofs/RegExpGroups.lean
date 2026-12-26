import RegExpParse

namespace ECMA.RegExp.Groups
open JSText

/- Named group declarations in the capture-insensitive fragment. No
   capture value, replacement text or legacy RegExp property is observed.
   Escape pairs and bracket contents pass through intact. Only a group
   opener outside a class can introduce a name. ES2025 allows some
   repeated names across disjoint alternatives, which we reject here. -/
open Source

def nameUnit (c : Nat) : Bool := c < 128 && wordUnit c

def validName (id : Codes) : Bool :=
  !id.isEmpty && !numberHead id && id.all nameUnit

def name (raw : Codes) : Option (Codes × Codes) := do
  let id := raw.takeWhile nameUnit
  let 62 :: rest := raw.drop id.length | none
  _root_.guard (validName id)
  return (id,rest)

structure Body where
  chars : Codes
  names : List Codes
  deriving DecidableEq, Repr

def ordinary (c : Nat) (inside : Bool) : Bool := c == 91 || (inside && c != 93)

def scan : Nat → Bool → Codes → Option Body
  | 0, _, _ => none
  | _ + 1, inside, [] => if inside then none else some ⟨[],[]⟩
  | n + 1, inside, 92 :: c :: tail => do
      let rest ← scan n inside tail
      return {rest with chars := 92 :: c :: rest.chars}
  | n + 1, false, 40 :: 63 :: 60 :: tail => do
      if tail.head?.any (fun c => c == 61 || c == 33) then
        let rest ← scan n false tail
        return {rest with chars := 40 :: 63 :: 60 :: rest.chars}
      let (id,after) ← name tail
      let rest ← scan n false after
      return ⟨40 :: 63 :: 58 :: rest.chars,id :: rest.names⟩
  | n + 1, inside, c :: tail => do
      let rest ← scan n (ordinary c inside) tail
      return {rest with chars := c :: rest.chars}

def Body.allowed (b : Body) : Bool :=
  decide b.names.Nodup && b.names.all validName && decide (b.chars.length ≤ Reader.sourceLimit)

def normalize (raw : Codes) : Option Body :=
  if raw.length ≤ Reader.sourceLimit then (scan (raw.length + 1) false raw).filter Body.allowed
  else none

theorem allowed {raw : Codes} {b : Body} (parsed : normalize raw = some b) :
    raw.length ≤ Reader.sourceLimit ∧ b.chars.length ≤ Reader.sourceLimit ∧
      b.names.Nodup ∧ ∀ id ∈ b.names, validName id = true := by
  unfold normalize at parsed
  split at parsed
  · rename_i size
    have h := (Option.filter_eq_some_iff.mp parsed).2
    simp only [Body.allowed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact ⟨size,h.2,h.1.1,h.1.2⟩
  · contradiction

theorem escapes (n : Nat) (inside : Bool) (c : Nat) (tail : Codes) :
    scan (n + 1) inside (92 :: c :: tail) = do
      let rest ← scan n inside tail
      return {rest with chars := 92 :: c :: rest.chars} := by rw [scan]

theorem in_bracket (n : Nat) (tail : Codes) :
    scan (n + 1) true (40 :: tail) = do
      let rest ← scan n true tail
      return {rest with chars := 40 :: rest.chars} := by
  simp [scan,ordinary]

theorem opener {n : Nat} {tail after : Codes} {id : Codes} {b : Body}
    (found : name tail = some (id,after))
    (group : tail.head?.any (fun c => c == 61 || c == 33) = false)
    (parsed : scan n false after = some b) :
    scan (n + 1) false (40 :: 63 :: 60 :: tail) =
      some ⟨40 :: 63 :: 58 :: b.chars,id :: b.names⟩ := by
  rw [scan]
  simp [group,found,parsed]

end ECMA.RegExp.Groups
