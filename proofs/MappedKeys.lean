import RecordKeys

namespace Source.Scalar
open Structural

/- Required data properties only. The key binder scopes over the
   right-hand type, never the constraint. No optionality or renaming. -/
structure MappedKeys where
  binder : List Nat
  keys : List Item
  value : List Item

namespace MappedKeys

def parse (items : List Item) : Option MappedKeys := do
  let members := if items.head?.any (·.named "readonly") then items.tail else items
  let .group 91 (.word name :: .word op :: keys) :: .punct 58 :: rhs := members | none
  guard (op == letters "in" && !keys.isEmpty)
  let value := if rhs.getLast?.any (fun t => t.atCode 59 || t.atCode 44) then rhs.dropLast else rhs
  guard (!value.isEmpty)
  return ⟨name,keys,value⟩

def build (read : Key → Option Field) : List Key → Option Shape
  | [] => some []
  | k :: keys => do return (k,← read k) :: (← build read keys)

theorem build_iff {read : Key → Option Field} {keys : List Key} {row : Shape}
    (ok : build read keys = some row) (k : Key) (f : Field) :
    (k,f) ∈ row ↔ k ∈ keys ∧ read k = some f := by
  induction keys generalizing row with
  | nil => simp [build] at ok; subst row; simp
  | cons x rest ih =>
    cases h : read x <;> cases r : build read rest <;> simp [build,h,r] at ok
    subst row
    simp only [List.mem_cons,Prod.mk.injEq,ih r]
    grind

def schema (keys : Labels) (read : Key → Option Field) : Option Schema := do
  let row ← build read keys.values
  guard (decide (row.map Prod.fst).Nodup)
  return .last row

theorem exact_property {read : Key → Option Field} {keys : Labels} {s : Schema}
    (ok : schema keys read = some s) (k : Key) (f : Field) :
    (∃ row ∈ s.rows, row.lookup k = some f) ↔ k ∈ keys.values ∧ read k = some f := by
  cases h : build read keys.values with
  | none => simp [schema,h] at ok
  | some row =>
    by_cases nd : (row.map Prod.fst).Nodup
    · simp [schema,h,nd,guard] at ok
      subst s
      simp only [Schema.rows,List.mem_singleton,exists_eq_left]
      rw [← build_iff h k f]
      exact ⟨lookup_mem, lookup_of_mem nd⟩
    · simp [schema,h,nd,guard] at ok
      cases ok

end MappedKeys
end Source.Scalar
