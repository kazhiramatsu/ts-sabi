import EcmaArrayQuadratic

namespace ECMA.Arrays.Threshold

/- Each predicate compares a linear function of the capture plus a
   quadratic in the item to zero. At any fixed item, the cut values
   for the capture are integer quotients of quadratics. -/
structure Rule where
  weight : Int
  fixed : Quad

def Rule.eval (p : Rule) (c x : Int) := c*p.weight + p.fixed.eval x

structure Curve where
  period : Nat
  numerator : Quad
  shift : Int

def Curve.modulus (p : Curve) : Int := (↑p.period : Int) + 1
def Curve.eval (p : Curve) (x : Int) := p.numerator.eval x / p.modulus + p.shift
def Curve.previous (p : Curve) : Curve := {p with shift := p.shift-1}
def Curve.origin : Curve := ⟨0,⟨0,0,0⟩,0⟩

def frontiers (m : Int) (q : Quad) : List Curve :=
  [⟨m.toNat-1, q.negative.plus ⟨0,0,-1⟩, 1⟩, ⟨m.toNat-1, q.negative, 1⟩]

def Rule.paths (p : Rule) :=
  if p.weight < 0 then frontiers (-p.weight) p.fixed.negative
  else if p.weight = 0 then [] else frontiers p.weight p.fixed

def boundaries (rules : List Rule) := rules.flatMap Rule.paths

def routes (rules : List Rule) :=
  Curve.origin :: (boundaries rules).flatMap (fun p => [p,p.previous])

theorem Curve.positive (p : Curve) : 0 < p.modulus := by unfold modulus; omega

theorem Curve.eval_previous (p : Curve) (x : Int) : p.previous.eval x = p.eval x - 1 := by
  unfold previous eval
  dsimp only [modulus]
  omega

theorem Curve.eval_origin (x : Int) : origin.eval x = 0 := by
  simp [origin,eval,Quad.eval,modulus]

theorem frontiers_eq {m : Int} (positive : 0 < m) (q : Quad) (x : Int) :
    (frontiers m q).map (fun p => p.eval x) = increasingCuts m (q.eval x) := by
  have eq : (↑(m.toNat-1) : Int) + 1 = m := by omega
  simp only [frontiers,increasingCuts,List.map_cons,List.map_nil,Curve.eval,Curve.modulus,
    eq,Quad.eval_plus,Quad.eval_negative]
  have constant : (Quad.mk 0 0 (-1)).eval x = -1 := by simp [Quad.eval]
  rw [constant]
  rfl

theorem Rule.frontiers_eq (p : Rule) (x : Int) :
    p.paths.map (fun q => q.eval x) = lineCuts p.weight (p.fixed.eval x) := by
  rw [paths,lineCuts]
  split
  next neg =>
    rw [Threshold.frontiers_eq (by omega),Quad.eval_negative]
  next =>
    split
    · rfl
    next => exact Threshold.frontiers_eq (by omega) _ _

theorem routes_eq (rules : List Rule) (x : Int) :
    (routes rules).map (fun p => p.eval x) =
      points ((boundaries rules).map (fun p => p.eval x)) := by
  simp [points,neighbors,routes,List.map_flatMap,List.flatMap_map,
    Curve.eval_previous,Curve.eval_origin]

def Equivalent (rules : List Rule) (c x d y : Int) :=
  ∀ r ∈ rules, SameSign (r.eval c x) (r.eval d y)

theorem route_represents (rules : List Rule) (c x : Int) :
    ∃ p ∈ routes rules, Equivalent rules c x (p.eval x) x := by
  obtain ⟨d,mem,region⟩ := represents ((boundaries rules).map (fun p => p.eval x)) c
  rw [← routes_eq] at mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  refine ⟨p,hp,fun r hr => ?_⟩
  apply line_same
  intro b hb
  rw [← r.frontiers_eq] at hb
  obtain ⟨path,hit,rfl⟩ := List.mem_map.mp hb
  exact region _ (List.mem_map.mpr ⟨path,List.mem_flatMap.mpr ⟨r,hr,hit⟩,rfl⟩)

end ECMA.Arrays.Threshold
