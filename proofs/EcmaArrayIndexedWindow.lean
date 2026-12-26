import EcmaArrayIndexedBranch

namespace ECMA.Arrays.Indexed

/- In a single window the width bound controls the number of sampled
   positions. Iterate from the left so a failure is at the least index. -/
open Sampling Sparse.RangeOps

abbrev Counterexample := Int × Nat × Int

def Window (expr : Formula) (l h : Nat) : Option Counterexample → Prop
  | none => ∀ i, l ≤ i → i < h → ∀ c x, expr.value c i x = 0
  | some (c,i,x) => l ≤ i ∧ i < h ∧ expr.value c i x ≠ 0 ∧
      ∀ j, l ≤ j → j < i → ∀ d y, expr.value d j y = 0

def Formula.probe (expr : Formula) (l k : Nat) : Option Counterexample := do
  let (c,x) ← varyInput expr (l+k)
  return (c,l+k,x)

def Formula.window (expr : Formula) (l h : Nat) :=
  (List.range (min (h-l) (width 1 2 1 expr))).findSome? (expr.probe l)

variable {expr : Formula} {l h i k : Nat} {c x : Int}

theorem found_in_order {α : Type} {n : Nat} {probe : Nat → Option α} {a : α}
    (found : (List.range n).findSome? probe = some a) :
    ∃ i, i < n ∧ probe i = some a ∧ ∀ j, j < i → probe j = none := by
  obtain ⟨prior,i,later,split,hit,all⟩ := List.findSome?_eq_some_iff.mp found
  have len := congrArg List.length split
  rw [List.length_range, List.length_append,List.length_cons] at len
  have inside : prior.length < n := by omega
  have head := List.getElem?_range inside
  rw [split,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at head
  have eq : i = prior.length := Option.some.inj head
  refine ⟨i,by omega,hit,fun j small => ?_⟩
  have elem := List.getElem?_range (n := n) (i := j) (by omega)
  rw [split,List.getElem?_append_left (by omega)] at elem
  exact all j (List.mem_of_getElem? elem)

theorem Formula.probe_none (ok : arithmetic expr = true) (found : expr.probe l k = none) :
    ∀ c x, expr.value c (l+k) x = 0 := by
  cases result : varyInput expr (l+k) with
  | none => exact varyInput_none ok result
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [probe,result] at found
    contradiction

theorem Formula.probe_some (ok : arithmetic expr = true)
    (found : expr.probe l k = some (c,i,x)) :
    i = l+k ∧ expr.value c (l+k) x ≠ 0 := by
  obtain ⟨⟨a,b⟩,h,ret⟩ := Option.bind_eq_some_iff.mp found
  cases ret
  exact ⟨rfl,varyInput_some ok h⟩

theorem Formula.window_correct (ok : arithmetic expr = true) (l h : Nat) :
    Window expr l h (expr.window l h) := by
  cases result : expr.window l h with
  | none =>
    have all (i : Nat) (lo : l ≤ i) (hi : i < h) (small : i < l + width 1 2 1 expr) :
        ∀ c x, expr.value c i x = 0 := by
      have inside : i-l < min (h-l) (width 1 2 1 expr) := by omega
      have h := probe_none ok (List.findSome?_eq_none_iff.mp result (i-l) (List.mem_range.mpr inside))
      rw [Nat.add_sub_of_le lo] at h
      exact h
    intro i lo hi c x
    by_cases small : i < l + width 1 2 1 expr
    · exact all i lo hi small c x
    rw [← index_poly expr ok]
    apply Polynomial.enough_roots (width 1 2 1 expr) _ l (encode_length [c] [0,1] [x] expr)
    intro j low bound
    rw [index_poly expr ok]
    exact all j low (by omega) bound c x
  | some triple =>
    obtain ⟨c,i,x⟩ := triple
    obtain ⟨k,inside,hit,prior⟩ := found_in_order result
    obtain ⟨rfl,diff⟩ := probe_some ok hit
    refine ⟨by omega,by omega,diff,fun j lo hi => ?_⟩
    have zero := probe_none ok (prior (j-l) (by omega))
    rw [Nat.add_sub_of_le lo] at zero
    exact zero

theorem Formula.uniform_window (ok : expr.supported = true) (stable : NoCuts l h expr.cuts) :
    Window expr l h ((expr.specialize l).window l h) := by
  have cert := window_correct (expr.specialized l) l h
  cases answer : (expr.specialize l).window l h with
  | none =>
    rw [answer] at cert
    intro i lo hi c x
    rw [← expr.specialize_at ok lo hi stable]
    exact cert i lo hi c x
  | some triple =>
    rw [answer] at cert
    obtain ⟨c,i,x⟩ := triple
    obtain ⟨lo,hi,neq,prior⟩ := cert
    rw [expr.specialize_at ok lo hi stable] at neq
    refine ⟨lo,hi,neq,fun j a b d y => ?_⟩
    rw [← expr.specialize_at ok a (by omega) stable]
    exact prior j a b d y

end ECMA.Arrays.Indexed
