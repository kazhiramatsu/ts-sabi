import EcmaArrayRangeCritical

namespace ECMA.Arrays.Sparse.RangeOps

/- A fill value accepted by the source reader is an integer polynomial
   in the single captured bigint. Coefficients are stored in ascending
   degree. Equality allows trailing zero coefficients. -/
namespace Polynomial

def eval (x : Int) : List Int → Int
  | [] => 0
  | a :: rest => a + x * eval x rest

def plus : List Int → List Int → List Int
  | [], b => b
  | a :: l, [] => a :: l
  | a :: l, b :: r => (a+b) :: plus l r

def scale (x : Int) (p : List Int) := p.map (x * ·)

def mul : List Int → List Int → List Int
  | [], _ => []
  | a :: l, r => plus (scale a r) (0 :: mul l r)

def same (p q : List Int) := (plus p (scale (-1) q)).all (· == 0)

theorem eval_plus (p q : List Int) (x : Int) :
    eval x (plus p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [eval,plus]
  | cons a l ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b r =>
      rw [plus, eval, eval, eval, ih, Int.mul_add]
      omega

theorem eval_scale (p : List Int) (x k : Int) : eval x (scale k p) = k * eval x p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a l ih =>
    change eval x ((k*a) :: scale k l) = _
    rw [eval, eval, ih, Int.mul_add, ← Int.mul_assoc x, Int.mul_comm x k, Int.mul_assoc]

theorem eval_mul (p q : List Int) (x : Int) :
    eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [eval,mul]
  | cons a l ih =>
    rw [mul, eval_plus, eval_scale, eval, eval, ih, Int.add_mul, Int.zero_add, Int.mul_assoc]

/-- If a polynomial vanishes at every positive integer, its constant
    coefficient is divisible by arbitrarily large integers. Removing it
    and cancelling x gives the same hypothesis for the tail. -/
theorem zero_coefficients (p : List Int) (zero : ∀ x : Int, 0 < x → eval x p = 0) :
    p.all (· == 0) = true := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    let z : Int := a.natAbs + 1
    have large : 0 < z := by unfold z; omega
    have atZ := zero z large
    rw [eval] at atZ
    have factor : z ∣ a := by
      refine ⟨-eval z l,?_⟩
      rw [Int.mul_neg]
      omega
    have const := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs factor (by unfold z; omega)
    subst a
    have rest : ∀ x : Int, 0 < x → eval x l = 0 := by
      intro x pos
      have hx := zero x pos
      rw [eval, Int.zero_add] at hx
      exact (Int.mul_eq_zero.mp hx).resolve_left (by omega)
    rw [List.all_cons, ih rest]
    rfl

theorem eval_zero (p : List Int) (zero : p.all (· == 0) = true) (x : Int) : eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at zero
    simp [eval, zero.1, ih zero.2]

theorem same_iff (p q : List Int) : same p q = true ↔ ∀ x, eval x p = eval x q := by
  constructor
  · intro ok x
    have h := eval_zero _ ok x
    rw [eval_plus,eval_scale] at h
    omega
  · intro eq
    apply zero_coefficients
    intro x _
    rw [eval_plus,eval_scale,eq x]
    omega

end Polynomial

open Indexed

def arithmetic : Formula → Bool
  | .branch .. => false
  | .neg e => arithmetic e
  | .add a b | .sub a b | .mul a b => arithmetic a && arithmetic b
  | _ => true

def coefficients : Formula → List Int
  | .capture => [0,1]
  | .literal n => [n]
  | .neg e => Polynomial.scale (-1) (coefficients e)
  | .add a b => Polynomial.plus (coefficients a) (coefficients b)
  | .sub a b => Polynomial.plus (coefficients a) (Polynomial.scale (-1) (coefficients b))
  | .mul a b => Polynomial.mul (coefficients a) (coefficients b)
  | _ => []

theorem polynomial_value (e : Formula) (ok : arithmetic e = true) (c : Int) :
    Polynomial.eval c (coefficients e) = e.value c 0 0 := by
  induction e with
  | capture | literal | input | position => simp [coefficients,Formula.value,Polynomial.eval]
  | neg e ih =>
    rw [coefficients,Polynomial.eval_scale,ih ok, Formula.value]
    omega
  | add a b l r | sub a b l r | mul a b l r =>
    simp only [arithmetic, Bool.and_eq_true] at ok
    simp only [coefficients, Polynomial.eval_plus, Polynomial.eval_mul, Polynomial.eval_scale,
      l ok.1, r ok.2, Formula.value]
    all_goals omega
  | branch => contradiction

def Step.arithmeticOnly : Step → Bool
  | .fill e _ _ => arithmetic e
  | _ => true

def File.arithmeticOnly (f : File) :=
  f.edit.steps.all Step.arithmeticOnly && f.spec.steps.all Step.arithmeticOnly

end ECMA.Arrays.Sparse.RangeOps
