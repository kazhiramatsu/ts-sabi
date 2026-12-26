import EcmaArrayRangeCritical

namespace ECMA.Arrays.Sparse.RangeOps

/- Values at two lengths certify an affine index on that whole closed
   interval. Natural subtraction and clipping are evaluated only when
   both endpoints justify the same linear branch. -/
structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq

structure Mix where
  a : Nat
  b : Nat
  pos : 0 < a + b

def Span.atPoint (s : Span) (w : Mix) (x : Nat) : Prop :=
  (w.a + w.b) * x = w.a*s.lo + w.b*s.hi

def Span.fix (n : Nat) : Span := ⟨n,n⟩
def Span.plus (s t : Span) : Span := ⟨s.lo + t.lo,s.hi + t.hi⟩
def Span.below (s t : Span) := s.lo ≤ t.lo ∧ s.hi ≤ t.hi
instance (s t : Span) : Decidable (s.below t) := by unfold Span.below; infer_instance

def Span.minus (s t : Span) : Option Span :=
  if t.below s then some ⟨s.lo-t.lo,s.hi-t.hi⟩
  else if s.below t then some (fix 0) else none

def Span.lesser (s t : Span) : Option Span :=
  if s.below t then some s else if t.below s then some t else none

def Span.strict (s t : Span) : Option Bool :=
  if (s.plus (fix 1)).below t then some true else if t.below s then some false else none

variable {w : Mix} {s t u : Span} {x y z : Nat}

theorem Span.interpolate (l h n : Nat) (lo : l ≤ n) (hi : n ≤ h) :
    ∃ w : Mix, (Span.mk l h).atPoint w n := by
  by_cases single : l = h
  · refine ⟨⟨1,0,by decide⟩,?_⟩
    simp [atPoint]
    omega
  · refine ⟨⟨h-n,n-l,by omega⟩,?_⟩
    dsimp only [atPoint]
    rw [show h-n+(n-l) = h-l by omega, Nat.sub_mul, Nat.sub_mul, Nat.sub_mul,
      Nat.mul_comm l n, Nat.mul_comm n h]
    have left := Nat.mul_le_mul_right l hi
    have right := Nat.mul_le_mul_right h lo
    rw [Nat.mul_comm h l, Nat.mul_comm n l] at left
    rw [Nat.mul_comm n h] at right
    rw [Nat.mul_comm h l, Nat.mul_comm n l, Nat.add_comm (_-_)]
    exact (Nat.sub_add_sub_cancel right left).symm

theorem Span.atPoint.unique (hx : s.atPoint w x) (hy : s.atPoint w y) : x = y :=
  Nat.eq_of_mul_eq_mul_left w.pos (hx.trans hy.symm)

theorem Span.atPoint.below (hx : s.atPoint w x) (hy : t.atPoint w y)
    (h : s.below t) : x ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ w.pos
  rw [hx,hy]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (Nat.mul_le_mul_left _ h.2)

theorem Span.at_fix (w : Mix) (x : Nat) : (fix x).atPoint w x := Nat.add_mul ..

theorem Span.atPoint.plus (hx : s.atPoint w x) (hy : t.atPoint w y) :
    (s.plus t).atPoint w (x+y) := by
  simp only [Span.plus, atPoint, Nat.mul_add] at *
  omega

theorem Span.atPoint.minus (hx : s.atPoint w x) (hy : t.atPoint w y)
    (ok : s.minus t = some u) : u.atPoint w (x-y) := by
  unfold Span.minus at ok
  split at ok
  next h =>
    cases ok
    have hl := Nat.mul_le_mul_left w.a h.1
    have hr := Nat.mul_le_mul_left w.b h.2
    have hm := Nat.mul_le_mul_left (w.a+w.b) (hy.below hx h)
    simp only [atPoint, Nat.mul_sub] at *
    omega
  next =>
    split at ok
    next h =>
      cases ok
      rw [Nat.sub_eq_zero_of_le (hx.below hy h)]
      exact at_fix ..
    contradiction

theorem Span.atPoint.lesser (hx : s.atPoint w x) (hy : t.atPoint w y)
    (ok : s.lesser t = some u) : u.atPoint w (min x y) := by
  unfold Span.lesser at ok
  split at ok
  next h =>
    cases ok
    rw [Nat.min_eq_left (hx.below hy h)]
    exact hx
  next =>
    split at ok
    next h =>
      cases ok
      rw [Nat.min_eq_right (hy.below hx h)]
      exact hy
    contradiction

theorem Span.atPoint.strict (hx : s.atPoint w x) (hy : t.atPoint w y)
    {b : Bool} (ok : s.strict t = some b) : decide (x < y) = b := by
  unfold Span.strict at ok
  split at ok
  next h =>
    cases ok
    exact decide_eq_true ((hx.plus (at_fix w 1)).below hy h)
  next =>
    split at ok
    next h =>
      cases ok
      exact decide_eq_false (Nat.not_lt_of_ge (hy.below hx h))
    contradiction

end ECMA.Arrays.Sparse.RangeOps
