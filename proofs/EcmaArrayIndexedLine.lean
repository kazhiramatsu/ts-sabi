import EcmaArrayIndexedRead

namespace ECMA.Arrays.Indexed

/- Branch guards may compare arbitrary affine integer expressions in
   the current index. The strict and inclusive cuts differ by one at
   an integral root. Integer division is only used with positive slope. -/
open AsyncFunctions (Comparison)

structure Line where
  slope : Int
  shift : Int

def Line.atIndex (p : Line) (i : Nat) := (i : Int)*p.slope + p.shift

def Line.negative (p : Line) : Line := ⟨-p.slope,-p.shift⟩
def Line.plus (p q : Line) : Line := ⟨p.slope+q.slope,p.shift+q.shift⟩
def Line.diff (p q : Line) := p.plus q.negative
def Line.times (p q : Line) : Option Line :=
  if p.slope = 0 then some ⟨p.shift*q.slope,p.shift*q.shift⟩
  else if q.slope = 0 then some ⟨p.slope*q.shift,p.shift*q.shift⟩
  else none

def Formula.line : Formula → Option Line
  | .literal x => some ⟨0,x⟩
  | .position => some ⟨1,0⟩
  | .neg a => a.line.map Line.negative
  | .add a b => do return (← a.line).plus (← b.line)
  | .sub a b => do return (← a.line).diff (← b.line)
  | .mul a b => do (← a.line).times (← b.line)
  | _ => none

def guardLine (a b : Formula) : Option Line := do
  return (← a.line).diff (← b.line)

def Line.increasingCuts (p : Line) : List Nat :=
  [((-p.shift - 1)/p.slope + 1).toNat, ((-p.shift)/p.slope + 1).toNat]

def Line.cuts (p : Line) : List Nat :=
  if p.slope < 0 then p.negative.increasingCuts
  else if p.slope = 0 then [] else p.increasingCuts

def NoCuts (l h : Nat) (cuts : List Nat) := ∀ b ∈ cuts, b ≤ l ∨ h ≤ b

variable {p q t : Line} {i l h : Nat}

theorem Line.at_negative (p : Line) (i : Nat) :
    p.negative.atIndex i = -p.atIndex i := by
  simp only [negative,atIndex,Int.mul_neg]
  omega

theorem Line.at_plus (p q : Line) (i : Nat) :
    (p.plus q).atIndex i = p.atIndex i + q.atIndex i := by
  simp only [plus,atIndex,Int.mul_add]
  omega

theorem Line.at_diff (p q : Line) (i : Nat) :
    (p.diff q).atIndex i = p.atIndex i - q.atIndex i := by
  rw [diff,at_plus,at_negative]
  omega

theorem Line.at_times (ok : p.times q = some t) (i : Nat) :
    t.atIndex i = p.atIndex i * q.atIndex i := by
  unfold times at ok
  split at ok
  next zero =>
    cases ok
    simp only [atIndex,zero]
    grind
  next =>
    split at ok
    next zero =>
      cases ok
      simp only [atIndex,zero]
      grind
    contradiction

theorem Formula.line_correct (expr : Formula) (ok : expr.line = some t) (i : Nat) (c x : Int) :
    expr.value c i x = t.atIndex i := by
  induction expr generalizing t with
  | capture | input | branch => contradiction
  | literal | position => cases ok; simp [value,Line.atIndex]
  | neg a ih =>
    obtain ⟨z,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [value,Line.at_negative,ih h]
  | add a b left right | sub a b left right =>
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    rw [value,left hu,right hv]
    first | exact (Line.at_plus ..).symm | exact (Line.at_diff ..).symm
  | mul a b left right =>
    obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
    rw [value,left hu,right hv,Line.at_times ret]

theorem guardLine_correct {a b : Formula} (ok : guardLine a b = some t) (i : Nat) (c x : Int) :
    a.value c i x - b.value c i x = t.atIndex i := by
  obtain ⟨u,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,hv,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases ret
  rw [a.line_correct hu,b.line_correct hv]
  exact (Line.at_diff ..).symm

theorem cut_comparison {m x : Int} (positive : 0 < m) (lo : l ≤ i) (hi : i < h)
    (cut : (x/m + 1).toNat ≤ l ∨ h ≤ (x/m + 1).toNat) :
    ((i : Int) * m ≤ x ↔ (l : Int) * m ≤ x) := by
  rw [← Int.le_ediv_iff_mul_le positive,← Int.le_ediv_iff_mul_le positive]
  omega

theorem Line.increasing (positive : 0 < p.slope) (lo : l ≤ i) (hi : i < h)
    (uniform : NoCuts l h p.increasingCuts) :
    (p.atIndex i < 0 ↔ p.atIndex l < 0) ∧ (p.atIndex i ≤ 0 ↔ p.atIndex l ≤ 0) := by
  have strict := cut_comparison (x := -p.shift - 1) positive lo hi
    (uniform _ (by simp [increasingCuts]))
  have weak := cut_comparison (x := -p.shift) positive lo hi
    (uniform _ (by simp [increasingCuts]))
  unfold atIndex
  omega

theorem Line.stable (lo : l ≤ i) (hi : i < h) (uniform : NoCuts l h p.cuts) :
    (p.atIndex i < 0 ↔ p.atIndex l < 0) ∧ (p.atIndex i ≤ 0 ↔ p.atIndex l ≤ 0) := by
  unfold cuts at uniform
  split at uniform
  next neg =>
    have positive : 0 < p.negative.slope := by unfold negative; dsimp only; omega
    have flip := increasing positive lo hi uniform
    rw [at_negative,at_negative] at flip
    omega
  next =>
    split at uniform
    next zero => simp [atIndex,zero]
    next => exact increasing (by omega) lo hi uniform

theorem guard_stable {a b : Formula} (op : Comparison) (ok : guardLine a b = some t)
    (lo : l ≤ i) (hi : i < h) (uniform : NoCuts l h t.cuts) (c x : Int) :
    op.eval (a.value c i x) (b.value c i x) = op.eval (a.value 0 l 0) (b.value 0 l 0) := by
  have stable := Line.stable lo hi uniform
  rw [← guardLine_correct ok i c x,← guardLine_correct ok l 0 0] at stable
  apply Bool.eq_iff_iff.mpr
  cases op <;> simp [Comparison.eval] <;> omega

end ECMA.Arrays.Indexed
