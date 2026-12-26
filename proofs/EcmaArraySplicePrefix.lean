import EcmaArraySpliceWitness

namespace ECMA.Arrays.Sparse.Splice

/- A bound on output lengths alone does not imply agreement of the
   arrays. Once the insertion lists agree, equality of the output
   lengths for every prefix does imply equality at the chosen length. -/
variable {p q : Patch} {xs : List Int} {c : Int}

theorem Patch.after_end (p : Patch) (xs : List Int) (c : Int) (small : xs.length ≤ p.start) :
    p.apply xs c = xs ++ p.values c := by
  rw [apply, edited, List.take_of_length_le small, List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem Patch.no_delete (p : Patch) (zero : p.remove = 0) (c : Int) : p.values c = [] := by
  have lim := p.enough
  have empty : p.items = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [values,empty]
  rfl

theorem Patch.before_other (first : p.start < q.start)
    (same : p.values c = q.values c)
    (sizes : ∀ k, k ≤ xs.length → p.lengthAt k = q.lengthAt k) :
    p.apply xs c = q.apply xs c := by
  by_cases small : xs.length ≤ p.start
  · rw [p.after_end _ _ small, q.after_end _ _ (by omega),same]
  have count := congrArg List.length same
  simp only [Patch.values,List.length_map] at count
  have atStart := sizes (p.start+1) (by omega)
  have atEnd := sizes _ (Nat.le_refl _)
  rw [lengthAt,lengthAt] at atStart atEnd
  have zero : p.remove = 0 := by omega
  rw [p.noop zero]
  by_cases endBefore : xs.length ≤ q.start
  · rw [q.after_end _ _ endBefore, ← same,p.no_delete zero,List.append_nil]
  · rw [q.noop (by omega)]

theorem Patch.agree_at (same : p.values c = q.values c)
    (sizes : ∀ k, k ≤ xs.length → p.lengthAt k = q.lengthAt k) :
    p.apply xs c = q.apply xs c := by
  by_cases order : p.start < q.start
  · exact before_other order same sizes
  by_cases back : q.start < p.start
  · exact (before_other back same.symm (fun k h => (sizes k h).symm)).symm
  have start : p.start = q.start := by omega
  have count := congrArg List.length same
  simp only [Patch.values,List.length_map] at count
  have atEnd := sizes _ (Nat.le_refl _)
  rw [lengthAt,lengthAt] at atEnd
  have stop : min (p.start+p.remove) xs.length = min (q.start+q.remove) xs.length := by omega
  rw [apply,apply,edited,edited,← drop_clipped xs (p.start+p.remove),stop,drop_clipped,start,same]

theorem Corresponds.prefix_correct {ts js : List Nat} {f : File}
    (pair : Corresponds ts js f) (valid : xs.length < NativeArray.limit)
    (same : f.edit.values c = f.spec.values c)
    (sizes : ∀ k, k ≤ xs.length → f.edit.lengthAt k = f.spec.lengthAt k) :
    check ts js xs c = some true := by
  have equal := (f.correct_iff c valid).mpr (Patch.agree_at same sizes)
  simp [check,NativeArray.valid,_root_.guard, readPair_iff.mpr pair,valid,equal]

end ECMA.Arrays.Sparse.Splice
