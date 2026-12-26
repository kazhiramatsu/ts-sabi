import EcmaArrayRangeWitness

/- A finite maximum principle for two symbolic selections at fixed
   array length. Between breakpoints each selection is an affine index
   or a constant. Their distance is discretely convex, so its leftmost
   positive maximum must occur at an endpoint or a breakpoint. -/
namespace ECMA.Arrays.Sparse.RangeOps

inductive Affine : Pick → Pick → Pick → Prop
  | source {l m r : Nat} (line : l+r = m+m) :
      Affine (.source l) (.source m) (.source r)
  | constant (x : Int) : Affine (.constant x) (.constant x) (.constant x)

def distance : Pick → Pick → Nat
  | .source i, .source j => (i-j) + (j-i)
  | .constant x, .constant y => if x=y then 0 else 1
  | _,_ => 1

def Smooth (n : Nat) (marks : List Nat) (f : Nat → Pick) : Prop :=
  ∀ i, 0 < i → i+1 < n → i ∉ marks → Affine (f (i-1)) (f i) (f (i+1))

theorem distance_zero (p q : Pick) : distance p q = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [distance] <;> omega

theorem Affine.symmetric {a b c : Pick} (h : Affine a b c) : Affine c b a := by
  cases h
  · exact .source (by omega)
  · exact .constant _

theorem Affine.convex {a b c x y z : Pick} (s : Affine a b c) (t : Affine x y z) :
    distance b y + distance b y ≤ distance a x + distance c z := by
  cases s <;> cases t <;> simp only [distance] <;> omega

theorem first_peak (f : Nat → Nat) (n : Nat) :
    ∃ i, i ≤ n ∧ (∀ j, j ≤ n → f j ≤ f i) ∧ ∀ j, j < i → f j < f i := by
  induction n with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_,by intros; omega⟩
    intro j h
    rw [show j = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨i, inside, max, first⟩ := ih
    by_cases larger : f i < f (n+1)
    · refine ⟨n+1,Nat.le_refl _,?_,fun j h => Nat.lt_of_le_of_lt (max j (by omega)) larger⟩
      intro j h
      by_cases eq : j = n+1
      · rw [eq]; exact Nat.le_refl _
      · exact Nat.le_trans (max j (by omega)) (Nat.le_of_lt larger)
    · refine ⟨i,by omega,?_,first⟩
      intro j h
      by_cases eq : j = n+1
      · rw [eq]; omega
      · exact max j (by omega)

theorem smooth_ext {n : Nat} {f g : Nat → Pick} {xs ys : List Nat}
    (a : Smooth n xs f) (b : Smooth n ys g)
    (same : ∀ i ∈ (0 :: (n-1) :: xs ++ ys), i < n → f i = g i) :
    ∀ i, i < n → f i = g i := by
  intro j inside
  let d := fun i => distance (f i) (g i)
  obtain ⟨i, bound, max, first⟩ := first_peak d (n-1)
  have top := max j (by omega)
  have mem : i ∈ (0 :: (n-1) :: xs ++ ys) := by
    by_cases member : i ∈ (0 :: (n-1) :: xs ++ ys)
    · exact member
    · simp only [List.mem_cons, List.mem_append] at member
      have lo : 0 < i := by omega
      have hi : i + 1 < n := by omega
      have affine := (a i lo hi (fun h => member (.inl (.inr (.inr h))))).convex
        (b i lo hi (fun h => member (.inr h)))
      have prev := first (i-1) (by omega)
      have next := max (i+1) (by omega)
      unfold d at prev next
      omega
  have zero : d i = 0 := (distance_zero ..).mpr (same i mem (by omega))
  exact (distance_zero ..).mp (Nat.eq_zero_of_le_zero (zero ▸ top))

end ECMA.Arrays.Sparse.RangeOps
