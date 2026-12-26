import EcmaArrayRootBound

namespace ECMA.Namespaces
open Source

/- A finite complete identity test for multivariate bigint polynomials.
   Each axis has one more sample than its degree bound. Keeping separate
   bounds avoids a Cartesian product over unrelated occurrences of a
   high-degree parameter. -/
open ECMA.Arrays.Sparse.RangeOps

inductive Operator where
  | add | sub | mul
  deriving DecidableEq, Repr

def Operator.apply (op : Operator) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

inductive Term where
  | literal (n : Int)
  | arg (index : Nat)
  | binary (op : Operator) (a b : Term)
  deriving DecidableEq, Repr

def argument (xs : List Int) (i : Nat) : Int := xs[i]?.getD 0

def Term.value (xs : List Int) : Term → Int
  | .literal n => n
  | .arg i => argument xs i
  | .binary op a b => op.apply (a.value xs) (b.value xs)

def Term.degree (axis : Nat) : Term → Nat
  | .literal _ => 0
  | .arg i => if axis = i then 1 else 0
  | .binary .mul a b => a.degree axis + b.degree axis
  | .binary .add a b | .binary .sub a b => max (a.degree axis) (b.degree axis)

def Term.slice (before after : List Int) : Term → List Int
  | .literal n => [n]
  | .arg i => if before.length = i then [0,1] else [argument (before ++ 0 :: after) i]
  | .binary .add a b => Polynomial.plus (a.slice before after) (b.slice before after)
  | .binary .sub a b => Polynomial.plus (a.slice before after) (Polynomial.scale (-1) (b.slice before after))
  | .binary .mul a b => Polynomial.mul (a.slice before after) (b.slice before after)

theorem argument_here (before after : List Int) (x : Int) :
    argument (before ++ x :: after) before.length = x := by
  simp [argument]

theorem argument_away (before after : List Int) (x : Int) (i : Nat) (h : before.length ≠ i) :
    argument (before ++ 0 :: after) i = argument (before ++ x :: after) i := by
  induction before generalizing i with
  | nil =>
    cases i
    · contradiction
    · rfl
  | cons a rest ih =>
    cases i
    · rfl
    · apply ih
      simpa using h

theorem Term.slice_length (p : Term) (before after : List Int) :
    (p.slice before after).length ≤ p.degree before.length + 1 := by
  induction p with
  | literal => exact Nat.le_refl _
  | arg i =>
    by_cases h : before.length = i <;> simp [slice,degree,h]
  | binary op a b left right =>
    cases op
    · rw [slice,Polynomial.size_plus,degree]; omega
    · rw [slice,Polynomial.size_plus,Polynomial.size_scale,degree]; omega
    · rw [slice,degree]
      exact Nat.le_trans (Polynomial.size_mul ..) (by omega)

theorem Term.slice_value (p : Term) (before after : List Int) (x : Int) :
    Polynomial.eval x (p.slice before after) = p.value (before ++ x :: after) := by
  induction p with
  | literal => simp [slice,Polynomial.eval,value]
  | arg i =>
    by_cases h : before.length = i
    · subst i
      simp [slice,Polynomial.eval,value,argument_here]
    · simp [slice,Polynomial.eval,value,h,argument_away before after x i h]
  | binary op a b left right =>
    cases op <;> simp [slice,Polynomial.eval_plus,Polynomial.eval_scale,Polynomial.eval_mul,
      left,right,value,Operator.apply] <;> omega

def Term.grid (p : Term) : Nat → Nat → List (List Int)
  | _, 0 => [[]]
  | i, n + 1 =>
    let rest := p.grid (i + 1) n
    (List.range (p.degree i + 1)).flatMap fun (j : Nat) => rest.map fun xs => (j : Int) :: xs

theorem Term.grid_length {p : Term} {xs : List Int} {i n : Nat} (mem : xs ∈ p.grid i n) :
    xs.length = n := by
  induction n generalizing i xs with
  | zero => simp [grid] at mem; simp [mem]
  | succ n ih =>
    simp only [grid,List.mem_flatMap,List.mem_map] at mem
    obtain ⟨_,_,tail,h,rfl⟩ := mem
    rw [List.length_cons,ih h]

theorem Term.extend (p : Term) (n : Nat) (before : List Int)
    (all : ∀ xs ∈ p.grid before.length n, p.value (before ++ xs) = 0) :
    ∀ xs : List Int, xs.length = n → p.value (before ++ xs) = 0 := by
  induction n generalizing before with
  | zero =>
    intro xs h
    obtain rfl := List.eq_nil_of_length_eq_zero h
    exact all [] (by simp [grid])
  | succ n ih =>
    intro xs len
    cases xs with
    | nil => contradiction
    | cons x rest =>
      rw [← slice_value]
      apply Polynomial.enough_roots (p.degree before.length + 1) _ 0 (slice_length ..)
      intro j _ hi
      rw [slice_value,show before ++ (j : Int) :: rest = (before ++ [(j : Int)]) ++ rest from by simp]
      apply ih (before ++ [(j : Int)]) _ rest (by simpa using len)
      intro ys mem
      simp only [List.length_append,List.length_cons,List.length_nil] at mem
      rw [List.append_assoc]
      exact all ((j : Int) :: ys) (List.mem_flatMap.mpr
        ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨ys,mem,rfl⟩⟩)

def Term.failure (p : Term) (n : Nat) := (p.grid 0 n).find? fun xs => p.value xs != 0

theorem Term.failure_none (p : Term) (n : Nat) :
    p.failure n = none ↔ ∀ xs : List Int, xs.length = n → p.value xs = 0 := by
  rw [failure,List.find?_eq_none]
  constructor
  · intro h
    apply p.extend n []
    intro xs mem
    simpa using h xs mem
  · intro h xs mem
    simp [h xs (grid_length mem)]

theorem Term.failure_some {p : Term} {n : Nat} {xs : List Int} (hit : p.failure n = some xs) :
    xs.length = n ∧ p.value xs ≠ 0 :=
  ⟨grid_length (List.mem_of_find?_eq_some hit),bne_iff_ne.mp (List.find?_some (p := fun xs => p.value xs != 0) hit)⟩

end ECMA.Namespaces
