import EcmaArrayRootBound

namespace ECMA.Arrays.Indexed.Sampling

/- Instantiate zero, one, or many occurrences of the varying variable
   by [0,1]. An arbitrary fixed bigint k is represented by [k]. The
   same width calculation works for each choice of varying variable. -/
open ECMA.Arrays.Sparse.RangeOps

def encode (c i x : List Int) : Formula → List Int
  | .capture => c
  | .position => i
  | .input => x
  | .literal n => [n]
  | .neg a => Polynomial.scale (-1) (encode c i x a)
  | .add a b => Polynomial.plus (encode c i x a) (encode c i x b)
  | .sub a b => Polynomial.plus (encode c i x a) (Polynomial.scale (-1) (encode c i x b))
  | .mul a b => Polynomial.mul (encode c i x a) (encode c i x b)
  | .branch .. => []

def width (c i x : Nat) : Formula → Nat
  | .capture => c
  | .position => i
  | .input => x
  | .literal _ => 1
  | .neg a => width c i x a
  | .add a b | .sub a b => max (width c i x a) (width c i x b)
  | .mul a b => width c i x a + (width c i x b - 1)
  | .branch .. => 0

theorem encode_length (c i x : List Int) (expr : Formula) :
    (encode c i x expr).length ≤ width c.length i.length x.length expr := by
  induction expr with
  | capture | input | position | branch | literal => exact Nat.le_refl _
  | neg a ih => rw [encode,width,Polynomial.size_scale]; exact ih
  | add a b left right | sub a b left right =>
    simp only [encode,width,Polynomial.size_plus,Polynomial.size_scale]
    all_goals omega
  | mul a b left right =>
    rw [encode,width]
    exact Nat.le_trans (Polynomial.size_mul ..) (by omega)

theorem encode_value (expr : Formula) (ok : arithmetic expr = true) (c i x : List Int)
    (z : Int) (n : Nat) (position : Polynomial.eval z i = n) :
    Polynomial.eval z (encode c i x expr) =
      expr.value (Polynomial.eval z c) n (Polynomial.eval z x) := by
  induction expr with
  | capture | input => rfl
  | literal => simp [encode,Formula.value,Polynomial.eval]
  | position => exact position
  | neg a ih => rw [encode, Polynomial.eval_scale, Formula.value,ih ok]; omega
  | add a b left right | sub a b left right | mul a b left right =>
    rw [arithmetic,Bool.and_eq_true] at ok
    simp only [encode,Polynomial.eval_plus,Polynomial.eval_mul,Polynomial.eval_scale,
      Formula.value,left ok.1,right ok.2]
    all_goals omega
  | branch => contradiction

theorem capture_poly (expr : Formula) (ok : arithmetic expr = true) (i : Nat) (x c : Int) :
    Polynomial.eval c (encode [0,1] [i] [x] expr) = expr.value c i x := by
  rw [encode_value expr ok _ _ _ _ i (by simp [Polynomial.eval])]
  simp [Polynomial.eval]

theorem input_poly (expr : Formula) (ok : arithmetic expr = true) (c : Int) (i : Nat) (x : Int) :
    Polynomial.eval x (encode [c] [i] [0,1] expr) = expr.value c i x := by
  rw [encode_value expr ok _ _ _ _ i (by simp [Polynomial.eval])]
  simp [Polynomial.eval]

theorem index_poly (expr : Formula) (ok : arithmetic expr = true) (c : Int) (x : Int) (i : Nat) :
    Polynomial.eval i (encode [c] [0,1] [x] expr) = expr.value c i x := by
  rw [encode_value expr ok _ _ _ _ i (by simp [Polynomial.eval])]
  simp [Polynomial.eval]

theorem input_extension (expr : Formula) (ok : arithmetic expr = true) (i : Nat) (c : Int)
    (samples : ∀ x : Nat, x < width 1 1 2 expr → expr.value c i x = 0) :
    ∀ x : Int, expr.value c i x = 0 := by
  intro x
  rw [← input_poly expr ok]
  apply Polynomial.enough_roots (width 1 1 2 expr) _ 0 (encode_length [c] [i] [0,1] expr)
  intro j _ hi
  rw [input_poly expr ok]
  exact samples j (by omega)

theorem index_extension (expr : Formula) (ok : arithmetic expr = true) (c x : Int)
    (samples : ∀ i : Nat, i < width 1 2 1 expr → expr.value c i x = 0) :
    ∀ i : Nat, expr.value c i x = 0 := by
  intro i
  rw [← index_poly expr ok]
  apply Polynomial.enough_roots (width 1 2 1 expr) _ 0 (encode_length [c] [0,1] [x] expr)
  intro j _ hi
  rw [index_poly expr ok]
  exact samples j (by omega)

end ECMA.Arrays.Indexed.Sampling
