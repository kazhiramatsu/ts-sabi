import EcmaArrayRangePolynomial

namespace ECMA.Arrays.Sparse.RangeOps.Polynomial

/- Interpolate from finitely many consecutive integer samples.
   Factoring out a known root strictly decreases the coefficient count
   of a nonempty polynomial, including any trailing zero coefficients. -/
def divided (root : Int) : List Int → List Int
  | [] => []
  | _ :: p => plus p (scale root (divided root p))

theorem size_plus (p q : List Int) : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus]
    | cons b q => rw [plus,List.length_cons,ih,List.length_cons,List.length_cons]; omega

theorem size_scale (a : Int) (p : List Int) : (scale a p).length = p.length := by
  simp [scale]

theorem size_mul (p q : List Int) : (mul p q).length ≤ p.length + (q.length - 1) := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    rw [mul,size_plus,size_scale,List.length_cons,List.length_cons]
    omega

theorem size_divided (root : Int) (p : List Int) :
    (divided root p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [divided,size_plus,size_scale,ih,List.length_cons]
    omega

theorem divided_eq (p : List Int) (root x : Int) :
    eval x p - eval root p = (x-root) * eval x (divided root p) := by
  induction p with
  | nil => simp [eval,divided]
  | cons a p ih =>
    rw [eval,eval,divided,eval_plus,eval_scale,Int.mul_add,← Int.mul_assoc _ root,
      Int.mul_comm _ root,Int.mul_assoc,← ih]
    grind

theorem enough_roots (count : Nat) (p : List Int) (start : Nat)
    (budget : p.length ≤ count) (all : ∀ j : Nat, start ≤ j → j < start + count → eval j p = 0) :
    ∀ x : Int, eval x p = 0 := by
  induction count generalizing p start with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (by omega : p.length = 0)
    rw [empty]
    exact fun _ => rfl
  | succ k ih =>
    have root := all start (Nat.le_refl _) (by omega)
    have smaller : (divided start p).length ≤ k := by rw [size_divided]; omega
    have vanish : ∀ j : Nat, start+1 ≤ j → j < start+1+k →
        eval j (divided start p) = 0 := by
      intro j lo hi
      have h := divided_eq p start j
      rw [root,all j (by omega) (by omega),Int.sub_zero] at h
      exact (Int.mul_eq_zero.mp h.symm).resolve_left (by omega)
    intro x
    have h := divided_eq p start x
    rw [root,ih _ _ smaller vanish x,Int.mul_zero,Int.sub_zero] at h
    exact h

end ECMA.Arrays.Sparse.RangeOps.Polynomial
