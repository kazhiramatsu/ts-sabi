import EcmaArrayRangeAffine

namespace ECMA.Arrays.Sparse.RangeOps

def edges (lo hi : Nat) := [lo-1, lo, hi-1, hi]

def transferred (r : Interval) (marks : List Nat) :=
  edges r.target (r.target+r.count) ++ marks ++ marks.map (fun i => r.target + (i-r.source))

def projectMarks (n : Nat) (marks : List Nat) : Step → List Nat
  | .reverse | .toReversed => marks.map (fun i => n-1-i)
  | .fill _ start stop => edges (start.position n) (stopAt n stop) ++ marks
  | .copyWithin target start stop => transferred (range n target start stop) marks

def follow (c : Int) (n : Nat) (f : Nat → Pick) (m : Step) (i : Nat) :=
  (m.pick c n i).compose f

def critical (steps : List Step) (n : Nat) := steps.foldl (projectMarks n) []

def File.points (f : File) (n : Nat) :=
  (0 :: (n-1) :: critical f.edit.steps n) ++ critical f.spec.steps n

variable {f : Nat → Pick} {marks : List Nat} {n lo hi i : Nat}

theorem either_side (low : 0 < i) (away : i ∉ edges lo hi) :
    (lo < i ∧ i+1 < hi) ∨ (i+1 < lo ∨ hi ≤ i-1) := by
  simp [edges] at away
  omega

theorem Smooth.mirror (h : Smooth n marks f) :
    Smooth n (marks.map fun j => n-1-j) (fun j => f (n-1-j)) := by
  intro i lo hi away
  dsimp only
  have sep : n-1-i ∉ marks := by
    intro mem
    apply away
    exact List.mem_map.mpr ⟨_,mem,by omega⟩
  have smooth := (h (n-1-i) (by omega) (by omega) sep).symmetric
  rw [show n-1-(i-1) = n-1-i+1 by omega, show n-1-(i+1) = n-1-i-1 by omega]
  exact smooth

theorem Smooth.fill (h : Smooth n marks f) (a b : Nat) (x : Int) :
    Smooth n (edges a b ++ marks) (fun j => if a ≤ j ∧ j < b then .constant x else f j) := by
  intro i lo hi away
  dsimp only
  rw [List.mem_append] at away
  rcases either_side lo (fun mem => away (.inl mem)) with inside | outside
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    exact .constant _
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h i lo hi (fun mem => away (.inr mem))

theorem Smooth.transfer (h : Smooth n marks f) {r : Interval} (valid : r.fits n) :
    Smooth n (transferred r marks) (fun j => f (origin r j)) := by
  intro i lo hi away
  dsimp only
  rw [transferred, List.mem_append, List.mem_append] at away
  rcases either_side lo (fun mem => away (.inl (.inl mem))) with inside | outside
  · unfold Interval.fits at valid
    let j := r.source+(i-r.target)
    have sep : j ∉ marks := by
      intro mem
      apply away
      exact .inr (List.mem_map.mpr ⟨j,mem,by unfold j; omega⟩)
    have smooth := h j (by unfold j; omega) (by unfold j; omega) sep
    have left : origin r (i-1) = j-1 := by unfold j; rw [origin]; split <;> omega
    have middle : origin r i = j := by unfold j; rw [origin]; split <;> omega
    have right : origin r (i+1) = j+1 := by unfold j; rw [origin]; split <;> omega
    rw [left,middle,right]
    exact smooth
  · have left : origin r (i-1) = i-1 := by rw [origin]; split <;> omega
    have middle : origin r i = i := by rw [origin]; split <;> omega
    have right : origin r (i+1) = i+1 := by rw [origin]; split <;> omega
    rw [left,middle,right]
    exact h i lo hi (fun mem => away (.inl (.inr mem)))

theorem Smooth.next (h : Smooth n marks f) (c : Int) (m : Step) :
    Smooth n (projectMarks n marks m) (follow c n f m) := by
  cases m with
  | reverse | toReversed => exact h.mirror
  | fill e a b =>
    have same : follow c n f (.fill e a b) =
        fun i => if a.position n ≤ i ∧ i < stopAt n b then .constant (e.value c 0 0) else f i := by
      funext i
      rw [follow, Step.pick]
      split <;> rfl
    rw [same]
    exact h.fill _ _ _
  | copyWithin target start stop =>
    have fit := interval_fits n target.number start.number (stop.map Index.number)
    simp only [interval, Index.clipped, stop_clipped] at fit
    exact h.transfer (r := range n target start stop) fit

theorem Smooth.walk (h : Smooth n marks f) (c : Int) (methods : List Step) :
    Smooth n (methods.foldl (projectMarks n) marks)
      (fun i => (pickAt c n methods i).compose f) := by
  induction methods generalizing f marks with
  | nil => exact h
  | cons m rest ih =>
    have step := ih (h.next c m)
    rw [List.foldl_cons]
    have eq : (fun i => (pickAt c n (m :: rest) i).compose f) =
        fun i => (pickAt c n rest i).compose (follow c n f m) := by
      funext i
      rw [pickAt]
      cases pickAt c n rest i <;> rfl
    rw [eq]
    exact step

theorem smooth_steps (c : Int) (n : Nat) (steps : List Step) :
    Smooth n (critical steps n) (pickAt c n steps) := by
  have start : Smooth n [] Pick.source := fun i lo _ _ => .source (by omega)
  have eq : (fun i => (pickAt c n steps i).compose Pick.source) = pickAt c n steps := by
    funext j
    cases pickAt c n steps j <;> rfl
  have result := start.walk c steps
  rw [eq] at result
  exact result

theorem File.points_iff (file : File) (c : Int) (n : Nat) :
    (∀ i, i < n → file.pick c n i = file.expect c n i) ↔
    ∀ i ∈ file.points n, i < n → file.pick c n i = file.expect c n i := by
  exact ⟨fun h i _ valid => h i valid, smooth_ext (smooth_steps c n file.edit.steps)
    (smooth_steps c n file.spec.steps)⟩

end ECMA.Arrays.Sparse.RangeOps
