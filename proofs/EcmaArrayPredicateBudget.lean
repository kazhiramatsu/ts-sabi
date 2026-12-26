import EcmaArrayPredicateGuards

namespace ECMA.Arrays.Threshold

/- The number of residue classes depends on the coefficients, not just
   source length. For wholly linear systems the two coordinates can be
   exchanged, so choose the cheaper orientation. The estimate does not
   require enumerating a single residue. -/
def estimate (rules : List Rule) :=
  ((routes rules).map fun p => (p.period+1) * (16*rules.length + 1)).sum

def Rule.flipped (q : Rule) : Rule := ⟨q.fixed.b,⟨0,q.weight,q.fixed.d⟩⟩

def preferFlip (rules : List Rule) :=
  rules.all (fun q => q.fixed.a == 0) && estimate (rules.map Rule.flipped) < estimate rules

def sample (rules : List Rule) :=
  if preferFlip rules then (candidates (rules.map Rule.flipped)).map Prod.swap else candidates rules

def volume (rules : List Rule) :=
  if preferFlip rules then estimate (rules.map Rule.flipped) else estimate rules

theorem length_bound {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (short : ∀ x, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := short x
    omega

theorem line_bound (m b : Int) : (lineCuts m b).length ≤ 2 := by
  rw [lineCuts]
  repeat' split
  all_goals simp [increasingCuts]

theorem interval_bound (m b d : Int) : (intervalCuts m b d).length ≤ 4 := by
  rw [intervalCuts,List.length_append]
  exact Nat.add_le_add (line_bound ..) (line_bound ..)

theorem Quad.up_bound (q : Quad) : q.upCuts.length ≤ 8 := by
  rw [upCuts,List.length_append]
  exact Nat.add_le_add (interval_bound ..) (interval_bound ..)

theorem Quad.bound (q : Quad) : q.cuts.length ≤ 8 := by
  rw [cuts]
  split
  · exact Nat.le_trans (line_bound ..) (by decide)
  · split <;> exact up_bound _

theorem section_bound (rules : List Rule) (p : Curve) (r : Int) :
    (points (sectionCuts rules p r)).length ≤ 16*rules.length + 1 := by
  have limited : (sectionCuts rules p r).length ≤ rules.length * 8 :=
    length_bound rules _ _ (fun q => (q.along p r).bound)
  have near : (neighbors (sectionCuts rules p r)).length ≤ (sectionCuts rules p r).length * 2 :=
    length_bound _ _ _ (by intro; exact Nat.le_refl _)
  rw [points,List.length_cons]
  omega

theorem Curve.bound (p : Curve) (rules : List Rule) :
    (p.candidates rules).length ≤ (p.period+1) * (16*rules.length + 1) := by
  unfold candidates
  conv => rhs; lhs; rw [← List.length_range (n := p.period+1)]
  apply length_bound
  intro r
  rw [List.length_map]
  exact section_bound ..

theorem candidates_bound (rules : List Rule) : (candidates rules).length ≤ estimate rules := by
  unfold candidates estimate
  generalize routes rules = ps
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (p.bound _) ih

theorem volume_bound (rules : List Rule) : (sample rules).length ≤ volume rules := by
  rw [sample,volume]
  split
  · rw [List.length_map]; exact candidates_bound _
  · exact candidates_bound _

theorem Rule.flipped_eval (q : Rule) (linear : q.fixed.a = 0) (c x : Int) :
    q.flipped.eval x c = q.eval c x := by
  simp only [flipped,eval,Quad.eval,linear,Int.mul_zero]
  omega

theorem sample_complete (rules : List Rule) (c x : Int) :
    ∃ point ∈ sample rules, Equivalent rules c x point.1 point.2 := by
  rw [sample]
  split
  next choose =>
    obtain ⟨⟨y,d⟩,mem,all⟩ := candidates_complete (rules.map Rule.flipped) x c
    refine ⟨(d,y),List.mem_map.mpr ⟨_,mem,rfl⟩, fun q h => ?_⟩
    have linear := beq_iff_eq.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp choose).1 q h)
    have same := all q.flipped (List.mem_map.mpr ⟨q,h,rfl⟩)
    change SameSign (q.flipped.eval x c) (q.flipped.eval y d) at same
    rw [q.flipped_eval linear,q.flipped_eval linear] at same
    exact same
  next => exact candidates_complete ..

end ECMA.Arrays.Threshold
