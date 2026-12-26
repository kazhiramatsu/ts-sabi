import SourceTemplate

/- A local export list changes only module visibility. Resolve it after
   the last declaration, so it can also precede a referenced function.
   An imported name, alias, or type cannot silently create a value. -/
namespace Source.LocalExports

abbrev Names := List (List Nat)

def nameList : List Item → Option Names
  | [.word n] | [.word n, .punct 44] => some [n]
  | .word n :: .punct 44 :: rest => (nameList rest).map (n :: ·)
  | _ => none

theorem nameList_ne {ids : List Item} {ns : Names} (h : nameList ids = some ns) : ns ≠ [] := by
  induction ids using nameList.induct generalizing ns <;> simp_all [nameList] <;> grind

def clause : List Item → Option (Names × List Item)
  | .word kw :: .group 123 ids :: tail => do
    guard (kw == letters "export")
    let rest ← match tail with
      | [] => some []
      | .punct 59 :: rest => some rest
      | _ => none
    let names ← if ids.isEmpty then some [] else nameList ids
    return (names, rest)
  | _ => none

abbrev Keys := List (List Nat × Bool)

def valid (keys : Keys) (names : Names) : Bool :=
  decide names.Nodup &&
    names.all fun n => keys.count (n,false) == 1 && !(keys.contains (n,true))

theorem valid_iff (keys : Keys) (names : Names) :
    valid keys names = true ↔ names.Nodup ∧
      ∀ n ∈ names, keys.count (n,false) = 1 ∧ (n,true) ∉ keys := by
  simp [valid]

theorem origin {keys : Keys} {names : Names} {n : List Nat} (ok : valid keys names = true)
    (listed : n ∈ names) : (n,false) ∈ keys ∧ (n,true) ∉ keys := by
  obtain ⟨count,notDirect⟩ := ((valid_iff _ _).mp ok).2 n listed
  exact ⟨List.count_pos_iff.mp (by omega),notDirect⟩

def published (direct : Bool) (names : Names) (n : List Nat) : Bool :=
  direct || names.contains n

theorem published_iff {direct : Bool} {names : Names} {n : List Nat} :
    published direct names n = true ↔ direct = true ∨ n ∈ names := by
  simp [published]

end Source.LocalExports
