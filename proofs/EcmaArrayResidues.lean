import EcmaArrayCurves

namespace ECMA.Arrays.Threshold

/- On each residue class of the item modulo the curve's denominator,
   the capture is itself a quadratic in the quotient. Every comparison
   can therefore be checked by the univariate sign procedure. -/
def Quad.stride (q : Quad) (m r : Int) : Quad :=
  ⟨q.a*m*m,(2*q.a*r+q.b)*m,q.eval r⟩

def Curve.expand (p : Curve) (r : Int) : Quad :=
  let q := p.numerator
  ⟨q.a*p.modulus, 2*q.a*r+q.b, p.eval r⟩

def Curve.recover (p : Curve) (r k : Int) := r + p.modulus*k

def Rule.along (q : Rule) (p : Curve) (r : Int) : Quad :=
  ((p.expand r).scale q.weight).plus (q.fixed.stride p.modulus r)

def sectionCuts (rules : List Rule) (p : Curve) (r : Int) :=
  rules.flatMap fun q => (q.along p r).cuts

def Curve.point (p : Curve) (r k : Int) :=
  let x := p.recover r k
  (p.eval x,x)

def Curve.candidates (p : Curve) (rules : List Rule) :=
  (List.range (p.period+1)).flatMap fun (r : Nat) =>
    (points (sectionCuts rules p r)).map (p.point r)

def candidates (rules : List Rule) : List (Int × Int) :=
  (routes rules).flatMap fun p => p.candidates rules

theorem Quad.eval_stride (q : Quad) (m r k : Int) :
    (q.stride m r).eval k = q.eval (r+m*k) := by
  unfold stride eval
  dsimp only
  grind

theorem Curve.eval_expand (p : Curve) (r k : Int) :
    (p.expand r).eval k = p.eval (p.recover r k) := by
  let q := p.numerator
  let extra := k*k*(q.a*p.modulus) + k*(2*q.a*r+q.b)
  have step : q.eval (p.recover r k) = q.eval r + p.modulus*extra := by
    unfold recover extra Quad.eval
    grind
  change extra + (q.eval r / p.modulus + p.shift) = q.eval (p.recover r k) / p.modulus + p.shift
  rw [step,Int.add_mul_ediv_left _ _ (Int.ne_of_gt p.positive)]
  omega

theorem Rule.along_eval (q : Rule) (p : Curve) (r k : Int) :
    (q.along p r).eval k = q.eval (p.eval (p.recover r k)) (p.recover r k) := by
  rw [along,Quad.eval_plus,Quad.eval_scale,Curve.eval_expand,Quad.eval_stride]
  rfl

theorem Curve.represents (p : Curve) (rules : List Rule) (x : Int) :
    ∃ point ∈ p.candidates rules, Equivalent rules (p.eval x) x point.1 point.2 := by
  let r := (x % p.modulus).toNat
  let k := x / p.modulus
  have residue : (r : Int) = x % p.modulus :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (Int.ne_of_gt p.positive))
  have bound := Int.emod_lt_of_pos x p.positive
  have small : r < p.period+1 := by unfold modulus at residue bound; omega
  have original : x = p.recover r k := by
    rw [recover,residue,Int.emod_add_mul_ediv]
  obtain ⟨t,mem,region⟩ := Threshold.represents (sectionCuts rules p r) k
  refine ⟨p.point r t,List.mem_flatMap.mpr
    ⟨r,List.mem_range.mpr small,List.mem_map.mpr ⟨t,mem,rfl⟩⟩,fun q present => ?_⟩
  have uniform : Region (q.along p r).cuts k t :=
    fun b hb => region b (List.mem_flatMap.mpr ⟨q,present,hb⟩)
  have h := Quad.stable uniform
  rw [Rule.along_eval,Rule.along_eval,← original] at h
  exact h

theorem candidates_complete (rules : List Rule) (c x : Int) :
    ∃ point ∈ candidates rules, Equivalent rules c x point.1 point.2 := by
  obtain ⟨p,use,first⟩ := route_represents rules c x
  obtain ⟨point,mem,second⟩ := p.represents rules x
  exact ⟨point,List.mem_flatMap.mpr ⟨p,use,mem⟩,
    fun q h => (first q h).trans (second q h)⟩

end ECMA.Arrays.Threshold
