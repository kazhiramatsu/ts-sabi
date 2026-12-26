import EcmaArrayPredicateBudget
import EcmaArrayPolynomialInputs

namespace ECMA.Arrays.Threshold

/- A polynomial may vanish at a representative of a sign region without
   vanishing everywhere in that region. Take as many consecutive samples
   near each boundary as the coefficient count permits. If a region is
   shorter, this includes every integer in it. -/
open Sparse.RangeOps

def block (w : Nat) (z : Int) := (List.range w).map fun (j : Nat) => z + (j : Int)

def grid (w : Nat) (cuts : List Int) :=
  block w 0 ++ cuts.flatMap fun b => block w b ++ block w (b - (w : Int))

theorem block_mem {x z : Int} {w : Nat} : x ∈ block w z ↔ z ≤ x ∧ x < z + (w : Int) := by
  rw [block,List.mem_map]
  constructor
  · rintro ⟨j,h,rfl⟩
    rw [List.mem_range] at h
    omega
  · intro h
    exact ⟨(x-z).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem grid_left {cuts : List Int} {b : Int} (w : Nat) (h : b ∈ cuts) :
    block w b ⊆ grid w cuts :=
  fun _ mem => List.mem_append_right _
    (List.mem_flatMap.mpr ⟨b,h,List.mem_append_left _ mem⟩)

theorem grid_right {cuts : List Int} {b : Int} (w : Nat) (h : b ∈ cuts) :
    block w (b-(w : Int)) ⊆ grid w cuts :=
  fun _ mem => List.mem_append_right _
    (List.mem_flatMap.mpr ⟨b,h,List.mem_append_right _ mem⟩)

theorem grid_covers (cuts : List Int) (w : Nat) (x : Int) :
    x ∈ grid w cuts ∨ ∃ z, block w z ⊆ grid w cuts ∧ ∀ y ∈ block w z, Region cuts x y := by
  cases left : (cuts.filter fun k => decide (k ≤ x)).max? with
  | some b =>
    obtain ⟨mem,top⟩ := List.max?_eq_some_iff.mp left
    obtain ⟨atCut,le⟩ := List.mem_filter.mp mem
    have before := of_decide_eq_true le
    by_cases close : x < b + (w : Int)
    · exact .inl (grid_left w atCut (block_mem.mpr ⟨before,close⟩))
    refine .inr ⟨b,grid_left w atCut,fun y here k hk => ?_⟩
    have bound := block_mem.mp here
    by_cases prior : k ≤ x
    · have small := top k (List.mem_filter.mpr ⟨hk,decide_eq_true prior⟩)
      omega
    · omega
  | none =>
    have above (k : Int) (mem : k ∈ cuts) : x < k := by
      by_cases outside : x < k
      · exact outside
      have present : k ∈ cuts.filter (fun i => decide (i ≤ x)) :=
        List.mem_filter.mpr ⟨mem,decide_eq_true (by omega)⟩
      rw [List.max?_eq_none_iff.mp left] at present
      contradiction
    cases right : cuts.min? with
    | none =>
      rw [List.min?_eq_none_iff.mp right]
      exact .inr ⟨0,List.subset_append_left _ _,fun _ _ _ mem => False.elim (List.not_mem_nil mem)⟩
    | some b =>
      obtain ⟨mem,bottom⟩ := List.min?_eq_some_iff.mp right
      have before := above b mem
      by_cases close : b - (w : Int) ≤ x
      · exact .inl (grid_right w mem (block_mem.mpr ⟨close,by omega⟩))
      refine .inr ⟨_,grid_right w mem,fun y here k hk => ?_⟩
      have bound := block_mem.mp here
      have small := bottom k hk
      omega

theorem vanishing_block (w : Nat) (p : List Int) (z : Int) (enough : p.length ≤ w)
    (all : ∀ y ∈ block w z, Polynomial.eval y p = 0) :
    ∀ x, Polynomial.eval x p = 0 := by
  induction w generalizing p z with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0)]
    exact fun _ => rfl
  | succ w ih =>
    have root := all z (block_mem.mpr (by omega))
    have bound : (Polynomial.divided z p).length ≤ w := by rw [Polynomial.size_divided]; omega
    have rest : ∀ y ∈ block w (z+1), Polynomial.eval y (Polynomial.divided z p) = 0 := by
      intro y mem
      have inside := block_mem.mp mem
      have hit := all y (block_mem.mpr (by omega))
      have eq := Polynomial.divided_eq p z y
      rw [hit,root,Int.sub_zero] at eq
      exact (Int.mul_eq_zero.mp eq.symm).resolve_left (by omega)
    intro x
    have eq := Polynomial.divided_eq p z x
    rw [root, ih _ _ bound rest x,Int.mul_zero,Int.sub_zero] at eq
    exact eq

theorem vanishing_grid {cuts : List Int} {w : Nat} {p : List Int} (x : Int) (enough : p.length ≤ w)
    (sampled : ∀ y ∈ grid w cuts, Region cuts x y → Polynomial.eval y p = 0) :
    Polynomial.eval x p = 0 := by
  rcases grid_covers cuts w x with here | ⟨z,sub,agrees⟩
  · exact sampled x here (fun _ _ => Iff.rfl)
  · exact vanishing_block w p z enough (fun y h => sampled y (sub h) (agrees y h)) x

end ECMA.Arrays.Threshold
