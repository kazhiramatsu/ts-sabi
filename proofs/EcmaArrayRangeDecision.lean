import EcmaArrayRangeCertificate

namespace ECMA.Arrays.Sparse.RangeOps

/- Bisection is only needed when a branch is not uniform, or when
   endpoints disagree. The fallback depth covers every legal array
   length. The empty array imposes no candidate comparisons. -/
def File.cover (f : File) : Nat → Nat → Nat → Bool
  | 0, l, h => f.certificate ⟨l,h⟩
  | fuel+1, l, h =>
    if f.certificate ⟨l,h⟩ then true
    else if h ≤ l then false
    else
      let m := (l+h)/2
      f.cover fuel l m && f.cover fuel (m+1) h

def File.decideAll (f : File) := f.arithmeticOnly && f.cover 32 1 maxLength

variable {f : File} {fuel l h n : Nat} {ts js : List Nat}

theorem File.cover_sound (ok : f.arithmeticOnly = true) (proof : f.cover fuel l h = true)
    (lo : l ≤ n) (hi : n ≤ h) : f.sameAt n := by
  induction fuel generalizing l h with
  | zero => exact certificate_sound (r := ⟨l,h⟩) ok proof lo hi
  | succ k ih =>
    rw [cover] at proof
    split at proof
    next yes => exact certificate_sound ok yes lo hi
    next =>
      split at proof
      · contradiction
      next =>
        obtain ⟨left,right⟩ := (Bool.and_eq_true _ _).mp proof
        by_cases first : n ≤ (l+h)/2
        · exact ih left lo first
        · exact ih right (by omega) hi

theorem File.cover_complete (ok : f.arithmeticOnly = true) (nonempty : l ≤ h)
    (enough : h-l < 2^fuel) (all : ∀ n, l ≤ n → n ≤ h → f.sameAt n) :
    f.cover fuel l h = true := by
  induction fuel generalizing l h with
  | zero =>
    rw [Nat.pow_zero] at enough
    obtain rfl : h = l := by omega
    exact certificate_single ok (all _ (Nat.le_refl _) (Nat.le_refl _))
  | succ k ih =>
    rw [cover]
    split
    · rfl
    next no =>
      split
      next same =>
        obtain rfl : h = l := by omega
        exact False.elim (no (certificate_single ok (all _ (Nat.le_refl _) (Nat.le_refl _))))
      next =>
        rw [Nat.pow_succ] at enough
        apply (Bool.and_eq_true _ _).mpr
        constructor
        · exact ih (by omega) (by omega) (fun n a b => all n a (by omega))
        · exact ih (by omega) (by omega) (fun n a b => all n (by omega) b)

theorem File.decideAll_iff (ok : f.arithmeticOnly = true) :
    f.decideAll = true ↔ ∀ (c : Int) (n i : Nat), n < NativeArray.limit → i < n →
      f.pick c n i = f.expect c n i := by
  rw [decideAll, Bool.and_eq_true]
  constructor
  · rintro ⟨regular,proof⟩ c n i legal inside
    exact cover_sound regular proof (n := n) (by omega) (by change n < 4294967296 at legal; unfold maxLength; omega)
      c i inside
  · intro all
    refine ⟨ok, cover_complete ok (by decide) (by decide) ?_⟩
    intro n _ hi c i inside
    exact all c n i (by change n < 4294967296; unfold maxLength at hi; omega) inside

theorem decideAll_correct (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true) :
    f.decideAll = true ↔ ProgramCorrect ts js :=
  (File.decideAll_iff ok).trans (characterize parsed).symm

theorem proved_all (parsed : readPair ts js = some f) (accepted : f.decideAll = true) :
    ProgramCorrect ts js :=
  (decideAll_correct parsed ((Bool.and_eq_true _ _).mp accepted).1).mp accepted

theorem refuted_all (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true)
    (failed : f.decideAll = false) : ¬ ProgramCorrect ts js := by
  intro correct
  rw [(decideAll_correct parsed ok).mpr correct] at failed
  contradiction

end ECMA.Arrays.Sparse.RangeOps
