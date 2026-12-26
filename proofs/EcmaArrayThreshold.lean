import EcmaArraySearchRead

namespace ECMA.Arrays.Threshold

/- A region is a set of integer points with the same answer to each
   threshold test. The integer to each side of each cut, together with
   zero, represents every nonempty region. -/
def Region (cuts : List Int) (x y : Int) : Prop := ∀ b ∈ cuts, x < b ↔ y < b

def neighbors (cuts : List Int) : List Int := cuts.flatMap (fun b => [b,b-1])

def points (cuts : List Int) := 0 :: neighbors cuts

def SameSign (x y : Int) : Prop := (x < 0 ↔ y < 0) ∧ (x ≤ 0 ↔ y ≤ 0)

variable {x y z t b m : Int} {cuts left right : List Int}

theorem SameSign.refl (x : Int) : SameSign x x := ⟨Iff.rfl,Iff.rfl⟩

theorem SameSign.trans (l : SameSign x y) (r : SameSign y z) : SameSign x z :=
  ⟨l.1.trans r.1,l.2.trans r.2⟩

theorem SameSign.neg (h : SameSign (-x) (-y)) : SameSign x y := by
  unfold SameSign at *
  omega

theorem SameSign.compare (h : SameSign (x-y) (z-t)) (op : AsyncFunctions.Comparison) :
    op.eval x y = op.eval z t := by
  unfold SameSign at h
  apply Bool.eq_iff_iff.mpr
  cases op <;> simp [AsyncFunctions.Comparison.eval] <;> omega

theorem Region.append (h : Region (left ++ right) x y) :
    Region left x y ∧ Region right x y :=
  ⟨fun n mem => h n (List.mem_append_left _ mem),fun n mem => h n (List.mem_append_right _ mem)⟩

theorem Region.between (h : Region cuts x y) (middle : x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x) :
    Region cuts x z := by
  intro k mem
  have := h k mem
  omega

theorem Region.add (h : Region cuts x y) (same : x < b ↔ y < b) :
    Region (b :: cuts) x y := by
  intro k mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact same
  · exact h k rest

theorem represents (cuts : List Int) (x : Int) :
    ∃ y ∈ points cuts, Region cuts x y := by
  induction cuts with
  | nil => exact ⟨0,by simp [points], fun _ mem => False.elim (List.not_mem_nil mem)⟩
  | cons b cuts ih =>
    obtain ⟨y,mem,h⟩ := ih
    have keep : y ∈ points (b::cuts) := by
      simp only [points,neighbors,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at *
      exact mem.imp_right (fun m => .inr (.inr m))
    by_cases same : x < b ↔ y < b
    · exact ⟨y,keep,h.add same⟩
    by_cases le : x < b
    · exact ⟨b-1,by simp [points,neighbors],(h.between (by omega)).add (by omega)⟩
    · exact ⟨b,by simp [points,neighbors],(h.between (by omega)).add (by omega)⟩

def increasingCuts (m d : Int) := [(-d-1)/m+1,(-d)/m+1]

def lineCuts (m d : Int) :=
  if m < 0 then increasingCuts (-m) (-d) else if m = 0 then [] else increasingCuts m d

theorem increasing_same (positive : 0 < m) (h : Region (increasingCuts m b) x y) :
    SameSign (x*m+b) (y*m+b) := by
  have strict := h ((-b-1)/m+1) (by simp [increasingCuts])
  have weak := h ((-b)/m+1) (by simp [increasingCuts])
  have bounded : x*m ≤ -b ↔ y*m ≤ -b := by
    rw [← Int.le_ediv_iff_mul_le positive,← Int.le_ediv_iff_mul_le positive]
    omega
  have lower : x*m ≤ -b-1 ↔ y*m ≤ -b-1 := by
    rw [← Int.le_ediv_iff_mul_le positive,← Int.le_ediv_iff_mul_le positive]
    omega
  unfold SameSign
  omega

theorem line_same (h : Region (lineCuts m b) x y) : SameSign (x*m+b) (y*m+b) := by
  unfold lineCuts at h
  split at h
  next =>
    have same := increasing_same (by omega : 0 < -m) h
    rw [Int.mul_neg, Int.mul_neg,← Int.neg_add,← Int.neg_add] at same
    exact SameSign.neg same
  next =>
    split at h
    next zero => rw [zero,Int.mul_zero,Int.mul_zero]; exact .refl _
    next => exact increasing_same (by omega) h

theorem square_bound (x d : Int) :
    x*x ≤ d ↔ 0 ≤ d ∧ -(d.toNat.sqrt : Int) ≤ x ∧ x ≤ (d.toNat.sqrt : Int) := by
  have pos : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have norm := Int.natAbs_mul x x
  constructor
  · intro bounded
    have h : x.natAbs ≤ d.toNat.sqrt := by
      by_cases small : x.natAbs ≤ d.toNat.sqrt
      · exact small
      have more := Nat.mul_le_mul (by omega : d.toNat.sqrt+1 ≤ x.natAbs)
        (by omega : d.toNat.sqrt+1 ≤ x.natAbs)
      have high := Nat.lt_succ_sqrt d.toNat
      rw [Nat.succ_eq_add_one] at high
      omega
    omega
  · intro bounded
    have less := Nat.mul_le_mul (by omega : x.natAbs ≤ d.toNat.sqrt)
      (by omega : x.natAbs ≤ d.toNat.sqrt)
    have high := Nat.sqrt_le d.toNat
    omega

end ECMA.Arrays.Threshold
