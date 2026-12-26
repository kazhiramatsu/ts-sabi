import EcmaArraySignGrid

namespace ECMA.Arrays.Threshold

/- A two-dimensional grid is sampled first across the capture and then
   along the residue classes of each item-dependent threshold curve.
   On both axes we retain the sign tests that select the actual piece. -/
open Sparse.RangeOps

def Curve.offsets (p : Curve) (w : Nat) (delta : Int) :=
  (List.range w).map fun (j : Nat) => {p with shift := p.shift + delta + j}

def gridRoutes (w : Nat) (rules : List Rule) :=
  Curve.origin.offsets w 0 ++ (boundaries rules).flatMap
    fun p => p.offsets w 0 ++ p.offsets w (-(w : Int))

def Curve.grid (p : Curve) (v : Nat) (rules : List Rule) :=
  (List.range (p.period+1)).flatMap fun (r : Nat) =>
    (Threshold.grid v (sectionCuts rules p r)).map (p.point r)

def productGrid (w v : Nat) (rules : List Rule) :=
  (gridRoutes w rules).flatMap fun p => p.grid v rules

structure Controlled (rules : List Rule) (f : Int → Int → Int) (w v : Nat) : Prop where
  across : ∀ c x, ∃ p : List Int, p.length ≤ w ∧
    ∀ d, Equivalent rules c x d x → Polynomial.eval d p = f d x
  along : ∀ (curve : Curve) (r t : Int), ∃ p : List Int, p.length ≤ v ∧
    ∀ k, Region (sectionCuts rules curve r) t k →
      Polynomial.eval k p = f (curve.point r k).1 (curve.point r k).2

theorem Curve.offsets_eq (p : Curve) (w : Nat) (delta x : Int) :
    (p.offsets w delta).map (fun q => q.eval x) = block w (p.eval x + delta) := by
  simp only [offsets,block,List.map_map,Function.comp_def,eval,modulus,Int.add_assoc]

theorem gridRoutes_eq (w : Nat) (rules : List Rule) (x : Int) :
    (gridRoutes w rules).map (fun p => p.eval x) =
      grid w ((boundaries rules).map (fun p => p.eval x)) := by
  simp [gridRoutes,grid,List.map_flatMap,List.flatMap_map,Curve.offsets_eq,
    Curve.eval_origin,Int.sub_eq_add_neg]

variable {rules : List Rule} {w v : Nat} {f : Int → Int → Int}

theorem section_equivalent (p : Curve) (r t k : Int)
    (uniform : Region (sectionCuts rules p r) t k) :
    Equivalent rules (p.point r t).1 (p.point r t).2 (p.point r k).1 (p.point r k).2 := by
  intro q mem
  have stable : Region (q.along p r).cuts t k :=
    fun b hb => uniform b (List.mem_flatMap.mpr ⟨q,mem,hb⟩)
  have same := Quad.stable stable
  rw [Rule.along_eval, Rule.along_eval] at same
  exact same

theorem Controlled.curve (control : Controlled rules f w v) (p : Curve)
    (tested : ∀ point ∈ p.grid v rules, f point.1 point.2 = 0) (x : Int) :
    f (p.eval x) x = 0 := by
  let r := (x % p.modulus).toNat
  let t := x / p.modulus
  have residue : (r : Int) = x % p.modulus :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ne_of_gt p.positive))
  have bound := Int.emod_lt_of_pos x p.positive
  have small : r < p.period+1 := by unfold Curve.modulus at residue bound; omega
  have original : p.recover r t = x := by rw [Curve.recover,residue,Int.emod_add_mul_ediv]
  obtain ⟨q,enough,agrees⟩ := control.along p r t
  have vanish : Polynomial.eval t q = 0 := by
    apply vanishing_grid (cuts := sectionCuts rules p r) t enough
    intro k mem same
    rw [agrees k same]
    apply tested
    exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr small,List.mem_map.mpr ⟨k,mem,rfl⟩⟩
  rw [agrees t (fun _ _ => Iff.rfl)] at vanish
  simpa only [Curve.point,original] using vanish

theorem Controlled.complete (control : Controlled rules f w v)
    (tested : ∀ point ∈ productGrid w v rules, f point.1 point.2 = 0) :
    ∀ c x, f c x = 0 := by
  intro c x
  obtain ⟨q,enough,agrees⟩ := control.across c x
  rw [← agrees c (fun _ _ => SameSign.refl _)]
  apply vanishing_grid (cuts := (boundaries rules).map (fun p => p.eval x)) c enough
  intro d mem region
  have same : Equivalent rules c x d x := by
    intro g present
    apply line_same
    intro b hb
    rw [← g.frontiers_eq] at hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact region _ (List.mem_map.mpr ⟨p,List.mem_flatMap.mpr ⟨g,present,hp⟩,rfl⟩)
  rw [agrees d same]
  rw [← gridRoutes_eq] at mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact control.curve p (fun point h => tested point (List.mem_flatMap.mpr ⟨p,hp,h⟩)) x

end ECMA.Arrays.Threshold
