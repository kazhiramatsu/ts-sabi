import EcmaArrayProductGrid

namespace ECMA.Arrays.Threshold

/- A conservative preflight bound. It does not evaluate any sample,
   materialize any residue classes, or unfold a captured bigint. -/
def gridEstimate (w v : Nat) (rules : List Rule) : Nat :=
  ((gridRoutes w rules).map fun p =>
    (p.period+1) * (v + rules.length*8*(v+v))).sum

theorem block_size (v : Nat) (z : Int) : (block v z).length = v := by simp [block]

theorem Curve.grid_bound (p : Curve) (rules : List Rule) (v : Nat) :
    (p.grid v rules).length ≤ (p.period+1) * (v + rules.length*8*(v+v)) := by
  unfold Curve.grid
  conv => rhs; lhs; rw [← List.length_range (n := p.period+1)]
  apply length_bound
  intro r
  have cuts : (sectionCuts rules p r).length ≤ rules.length*8 :=
    length_bound rules _ _ (fun q => (q.along p r).bound)
  rw [List.length_map,Threshold.grid,List.length_append,block_size]
  apply Nat.add_le_add_left
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ cuts)
  apply length_bound
  intro b
  rw [List.length_append,block_size,block_size]
  exact Nat.le_refl _

theorem productGrid_bound (w v : Nat) (rules : List Rule) :
    (productGrid w v rules).length ≤ gridEstimate w v rules := by
  unfold productGrid gridEstimate
  generalize gridRoutes w rules = ps
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (p.grid_bound ..) ih

end ECMA.Arrays.Threshold
