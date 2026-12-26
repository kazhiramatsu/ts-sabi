import EcmaArrayPolynomialPieces

namespace ECMA.Arrays.Indexed.Pieces

open Threshold Sparse.RangeOps

def coefficients (q : Quad) := [q.d,q.b,q.a]

def pointsFor (expr : Formula) (guards : List Rule) :=
  productGrid (width 2 1 expr) (width 3 2 expr) guards

def failure (expr : Formula) (guards : List Rule) :=
  (pointsFor expr guards).eraseDups.find? fun point => expr.value point.1 0 point.2 != 0

variable {expr : Formula} {guards : List Rule} {c x : Int}

theorem coefficients_correct (q : Quad) (t : Int) :
    Polynomial.eval t (coefficients q) = q.eval t := by
  simp only [Polynomial.eval,coefficients,Quad.eval]
  grind

theorem along_curve (expr : Formula) (ok : arithmetic expr = true) (p : Curve) (r k : Int) :
    Polynomial.eval k (Sampling.encode (coefficients (p.expand r)) [0] [r,p.modulus] expr) =
      expr.value (p.point r k).1 0 (p.point r k).2 := by
  rw [Sampling.encode_value expr ok _ _ _ _ 0 (by simp [Polynomial.eval]),
    coefficients_correct,Curve.eval_expand]
  have item : Polynomial.eval k [r,p.modulus] = p.recover r k := by
    simp [Polynomial.eval,Curve.recover,Int.mul_comm]
  rw [item]
  rfl

theorem controlled (ok : rules expr = some guards) :
    Controlled guards (fun c x => expr.value c 0 x) (width 2 1 expr) (width 3 2 expr) := by
  constructor
  · intro c x
    refine ⟨Sampling.encode [0,1] [0] [x] (piece c x expr),
      Nat.le_trans (Sampling.encode_length ..) (piece_width expr c x 2 1),?_⟩
    intro d same
    exact (Sampling.capture_poly (piece c x expr) (piece_arithmetic ..) 0 x d).trans
      (piece_correct expr ok same)
  · intro curve r t
    let q := piece (curve.point r t).1 (curve.point r t).2 expr
    refine ⟨Sampling.encode (coefficients (curve.expand r)) [0] [r,curve.modulus] q,
      Nat.le_trans (Sampling.encode_length ..) (piece_width expr _ _ 3 2),?_⟩
    intro k region
    rw [along_curve q (piece_arithmetic ..)]
    exact piece_correct expr ok (section_equivalent curve r t k region)

theorem failure_none (ok : rules expr = some guards) (noneFound : failure expr guards = none) :
    ∀ c x, expr.value c 0 x = 0 := by
  apply (controlled ok).complete
  intro point mem
  have yes := List.find?_eq_none.mp noneFound point (List.mem_eraseDups.mpr mem)
  exact Decidable.byContradiction fun ne => yes (bne_iff_ne.mpr ne)

theorem failure_some (found : failure expr guards = some (c,x)) : expr.value c 0 x ≠ 0 :=
  let yes := List.find?_some found
  bne_iff_ne.mp yes

end ECMA.Arrays.Indexed.Pieces
