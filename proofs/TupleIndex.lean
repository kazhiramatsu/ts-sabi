import ScalarDomain
import Numeral

/- Closed tuple types describe positions independently of the value of a
   particular array. A numeric index type collects all possible positions.
   An optional position also admits undefined. A final rest position
   contributes its element type at every later index. -/
namespace Source.Scalar.TupleIndex
open Primitive

structure Layout where
  fixed : List Domain
  rest : Option Domain

def Layout.atIndex (s : Layout) (i : Nat) : Option Domain :=
  s.fixed[i]?.orElse fun _ => s.rest

theorem fixed_position {s : Layout} {i : Nat} {d : Domain} (atPos : s.fixed[i]? = some d) :
    s.atIndex i = some d := by
  simp [Layout.atIndex,atPos]

theorem rest_position {s : Layout} {i : Nat} (late : s.fixed.length ≤ i) :
    s.atIndex i = s.rest := by
  simp [Layout.atIndex,List.getElem?_eq_none late]

def Layout.all (s : Layout) : Option Domain :=
  Domain.select fun a => (s.fixed ++ s.rest.toList).any fun d => d.tags.contains a

theorem all_positions {s : Layout} {d : Domain}
    (ok : s.all = some d) (a : Atom) :
    a ∈ d.tags ↔ ∃ i t, s.atIndex i = some t ∧ a ∈ t.tags := by
  rw [Domain.select_iff ok,List.any_eq_true]
  simp only [List.contains_iff_mem,List.mem_append,Option.mem_toList]
  constructor
  · rintro ⟨t,h|h,mem⟩
    · obtain ⟨i,atPos⟩ := List.mem_iff_getElem?.mp h
      exact ⟨i,t,fixed_position atPos,mem⟩
    · exact ⟨s.fixed.length,t,(rest_position (Nat.le_refl _)).trans h,mem⟩
  · rintro ⟨i,t,eq,mem⟩
    refine ⟨t,?_,mem⟩
    cases atPos : s.fixed[i]? with
    | some x =>
      have same : x = t := Option.some.inj ((fixed_position atPos).symm.trans eq)
      exact .inl (List.mem_iff_getElem?.mpr ⟨i,by rw [atPos,same]⟩)
    | none =>
      right
      simpa [Layout.atIndex,atPos] using eq

def slot (a : Atom) (optional : Bool) : Domain :=
  ⟨a,if optional then [.undef] else []⟩

theorem slot_iff (a b : Atom) (optional : Bool) :
    b ∈ (slot a optional).tags ↔ b = a ∨ (optional = true ∧ b = .undef) := by
  cases optional <;> simp [Domain.tags,slot]

private def atom (n : List Nat) : Option Atom :=
  if n == letters "bigint" then some .big else
  if n == letters "number" then some .num else
  if n == letters "boolean" then some .bool else
  if n == letters "string" then some .str else none

inductive Part where
  | fixed (tag : Atom) (optional : Bool)
  | rest (tag : Atom)

private def member : List Item → Option Part
  | [.word n] | [.word _,.punct 58,.word n] => do return .fixed (← atom n) false
  | [.word n,.punct 63] | [.word _,.punct 63,.punct 58,.word n] =>
    do return .fixed (← atom n) true
  | [.punct 46,.punct 46,.punct 46,.word n,.group 91 []]
  | [.punct 46,.punct 46,.punct 46,.word _,.punct 58,.word n,.group 91 []] =>
    do return .rest (← atom n)
  | _ => none

private def build (optional : Bool) : List Part → Option Layout
  | [] => some ⟨[],none⟩
  | [.rest a] => some ⟨[],some (slot a false)⟩
  | .fixed a opt :: more => do
    guard (!optional || opt)
    let shape ← build opt more
    return {shape with fixed := slot a opt :: shape.fixed}
  | _ => none

def parse : List Item → Option Layout
  | [.group 91 items] => do
    guard (!items.isEmpty)
    build false (← (items.splitOnP (Item.atCode 44)).mapM member)
  | [.word op,.group 91 items] => do
    guard (op == letters "readonly" && !items.isEmpty)
    build false (← (items.splitOnP (Item.atCode 44)).mapM member)
  | _ => none

def project (s : Layout) : List Item → Option Domain
  | [.word key] => do
    if key == letters "number" then return ← s.all
    guard (!key.isEmpty && decide (key.length ≤ 10))
    let i ← Numeral.scan 10 0 key
    guard (decide (i < 4294967295))
    s.atIndex i
  | _ => none

end Source.Scalar.TupleIndex
