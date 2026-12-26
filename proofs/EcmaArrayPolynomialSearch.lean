import EcmaArrayPolynomialInputs
import EcmaArrayRangeExact

namespace ECMA.Arrays.Indexed.Sampling

open ECMA.Arrays.Sparse.RangeOps

def difference (left right : Formula) (i : Nat) (x y : Int) :=
  Polynomial.plus (encode [0,1] [i] [x] left) (Polynomial.scale (-1) (encode [0,1] [i] [y] right))

def captureAt (left right : Formula) (i : Nat) (x y : Int) : Option Int :=
  let p := difference left right i x y
  let c := Polynomial.probe p
  if Polynomial.eval c p = 0 then none else some c

def sampleAt (expr : Formula) (i : Nat) (x : Nat) : Option (Int × Int) := do
  let c ← captureAt expr (.literal 0) i x x
  return (c,x)

def varyInput (expr : Formula) (i : Nat) : Option (Int × Int) :=
  (List.range (width 1 1 2 expr)).findSome? (sampleAt expr i)

variable {expr left right : Formula} {i : Nat} {c x y : Int}

theorem difference_eval (hl : arithmetic left = true) (hr : arithmetic right = true) :
    Polynomial.eval c (difference left right i x y) = left.value c i x - right.value c i y := by
  rw [difference,Polynomial.eval_plus,Polynomial.eval_scale,capture_poly left hl,capture_poly right hr]
  omega

theorem captureAt_none (hl : arithmetic left = true) (hr : arithmetic right = true)
    (noneFound : captureAt left right i x y = none) :
    ∀ c, left.value c i x = right.value c i y := by
  dsimp only [captureAt] at noneFound
  split at noneFound
  next zero =>
    intro c
    have h := Polynomial.eval_zero _ (Polynomial.probe_unique _ zero) c
    rw [difference_eval hl hr] at h
    omega
  contradiction

theorem captureAt_some (hl : arithmetic left = true) (hr : arithmetic right = true)
    (found : captureAt left right i x y = some c) :
    left.value c i x ≠ right.value c i y := by
  dsimp only [captureAt] at found
  split at found
  · contradiction
  next ne =>
    cases found
    rw [difference_eval hl hr] at ne
    omega

theorem varyInput_none (ok : arithmetic expr = true) (noneFound : varyInput expr i = none) :
    ∀ c x, expr.value c i x = 0 := by
  intro c
  apply input_extension expr ok
  intro j h
  have missing := List.findSome?_eq_none_iff.mp noneFound j (List.mem_range.mpr h)
  cases answer : captureAt expr (.literal 0) i j j with
  | none => exact captureAt_none ok (right := .literal 0) rfl answer c
  | some arg =>
    rw [sampleAt,answer] at missing
    contradiction

theorem varyInput_some (ok : arithmetic expr = true) (found : varyInput expr i = some (c,x)) :
    expr.value c i x ≠ 0 := by
  obtain ⟨_,j,_,_,matched,_⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨arg,h,ret⟩ := Option.bind_eq_some_iff.mp matched
  cases ret
  exact captureAt_some ok (right := .literal 0) rfl h

end ECMA.Arrays.Indexed.Sampling
