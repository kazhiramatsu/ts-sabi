import EcmaArrayRangeSpan

namespace ECMA.Arrays.Sparse.RangeOps

/- Candidate positions as length-dependent expressions. Evaluation is
   total at a fixed length, and interval evaluation is conservative. -/
inductive Coord where
  | size
  | lit (x : Nat)
  | plus (s t : Coord)
  | minus (s t : Coord)
  | lesser (s t : Coord)

def Coord.compute (n : Nat) : Coord → Nat
  | .size => n
  | .lit x => x
  | .plus s t => s.compute n + t.compute n
  | .minus s t => s.compute n - t.compute n
  | .lesser s t => min (s.compute n) (t.compute n)

def Coord.span (r : Span) : Coord → Option Span
  | .size => some r
  | .lit x => some (Span.fix x)
  | .plus s t => do return (← s.span r).plus (← t.span r)
  | .minus s t => do (← s.span r).minus (← t.span r)
  | .lesser s t => do (← s.span r).lesser (← t.span r)

def Coord.strict (r : Span) (s t : Coord) : Option Bool := do
  (← s.span r).strict (← t.span r)

def Coord.within (r : Span) (x lo hi : Coord) : Option Bool := do
  if ← strict r x lo then return false
  strict r x hi

def Coord.reflect (x : Coord) : Coord := .minus (.minus .size (.lit 1)) x

variable {n : Nat} {r u : Span} {w : Mix} {b : Bool} {x y z : Coord}

theorem Coord.certify (atN : r.atPoint w n) (expr : Coord)
    (ok : expr.span r = some u) : u.atPoint w (expr.compute n) := by
  induction expr generalizing u with
  | size => cases ok; exact atN
  | lit k => cases ok; exact Span.at_fix ..
  | plus s t left right =>
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨d,hd,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact (left ha).plus (right hd)
  | minus s t left right | lesser s t left right =>
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨d,hd,eq⟩ := Option.bind_eq_some_iff.mp rest
    first
    | exact (left ha).minus (right hd) eq
    | exact (left ha).lesser (right hd) eq

theorem Coord.certify_strict (atN : r.atPoint w n)
    (ok : strict r x y = some b) : decide (x.compute n < y.compute n) = b := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,hd,eq⟩ := Option.bind_eq_some_iff.mp rest
  exact (certify atN _ ha).strict (certify atN _ hd) eq

theorem Coord.certify_within (atN : r.atPoint w n)
    (ok : within r x y z = some b) :
    decide (y.compute n ≤ x.compute n ∧ x.compute n < z.compute n) = b := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
  have test := certify_strict atN ha
  cases a
  · have le := Nat.le_of_not_gt (of_decide_eq_false test)
    simpa only [le, true_and] using
      (show decide (x.compute n < z.compute n) = b from certify_strict atN rest)
  · cases rest
    exact decide_eq_false (fun h => Nat.not_lt_of_ge h.1 (of_decide_eq_true test))

theorem Coord.single (expr : Coord) (n : Nat) :
    expr.span (.fix n) = some (.fix (expr.compute n)) := by
  induction expr with
  | size | lit => rfl
  | plus s t left right => rw [span, left, right]; rfl
  | minus s t left right =>
    rw [span, left, right, compute]
    change (Span.fix _).minus (Span.fix _) = _
    by_cases h : t.compute n ≤ s.compute n
    · simp [Span.minus,Span.below,Span.fix,h]
    · have back := Nat.le_of_not_ge h
      simp [Span.minus,Span.below,Span.fix,h,back,Nat.sub_eq_zero_of_le back]
  | lesser s t left right =>
    rw [span, left, right, compute]
    change (Span.fix _).lesser (Span.fix _) = _
    by_cases h : s.compute n ≤ t.compute n
    · simp [Span.lesser,Span.below,Span.fix,h,Nat.min_eq_left h]
    · have back := Nat.le_of_not_ge h
      simp [Span.lesser,Span.below,Span.fix,h,back,Nat.min_eq_right back]

theorem Coord.single_strict (n : Nat) (x y : Coord) :
    strict (.fix n) x y = some (decide (x.compute n < y.compute n)) := by
  rw [strict, single, single]
  change (Span.fix _).strict (Span.fix _) = _
  by_cases h : x.compute n < y.compute n
  · simp [Span.strict, Span.below, Span.fix, Span.plus, h]
    omega
  · have back := Nat.le_of_not_gt h
    simp [Span.strict, Span.below, Span.fix, Span.plus, h,back]
    omega

theorem Coord.single_within (n : Nat) (x y z : Coord) :
    within (.fix n) x y z =
      some (decide (y.compute n ≤ x.compute n ∧ x.compute n < z.compute n)) := by
  rw [within, single_strict, single_strict]
  by_cases h : x.compute n < y.compute n
  · simp [h, Nat.not_le_of_gt h]
  · simp [h, Nat.le_of_not_gt h]

end ECMA.Arrays.Sparse.RangeOps
