import RecordFields

/- Combine exact tests with conditions known only at execution. Each
   unknown leaf permits either result. Even a condition with unknown
   leaves can rule out some variants, e.g. tag && payload > 0. -/
namespace Structural
open Primitive

inductive Observation where
  | unknown
  | fixed (answer : Bool)
  | literal (test : Test)
  | typeIs (key : Key) (tag : Guard)
  | negate (x : Observation)
  | both (l r : Observation)
  | either (l r : Observation)

namespace Observation

def possible (row : Shape) (b : Bool) : Observation → Bool
  | .unknown => true
  | .fixed x => x == b
  | .literal t => (t.eval (known row)).all (· == b)
  | .typeIs k g => (row.lookup k).all (fun f => decide (typeOf f.tag = g) == b)
  | .negate x => possible row (!b) x
  | .both l r => if b then possible row true l && possible row true r
      else possible row false l || possible row false r
  | .either l r => if b then possible row true l || possible row true r
      else possible row false l && possible row false r

-- The second operand only needs to be observed on the paths that read it.
def Observed (o : Object) (b : Bool) : Observation → Prop
  | .unknown => True
  | .fixed x => x = b
  | .literal t => ∀ v, t.eval (actual o) = some v → v = b
  | .typeIs k g => ∀ v, o k = some v → decide (typeOf v.tag = g) = b
  | .negate x => Observed o (!b) x
  | .both l r => if b then Observed o true l ∧ Observed o true r
      else Observed o false l ∨ (Observed o true l ∧ Observed o false r)
  | .either l r => if b then Observed o true l ∨ (Observed o false l ∧ Observed o true r)
      else Observed o false l ∧ Observed o false r

theorem retains {row : Shape} {o : Object} (model : Models row o)
    (obs : Observation) (b : Bool) (h : Observed o b obs) : possible row b obs = true := by
  induction obs generalizing b with
  | unknown => rfl
  | fixed x => exact beq_iff_eq.mpr h
  | literal t =>
    rw [possible]
    cases hrow : t.eval (known row) with
    | none => rfl
    | some x => exact beq_iff_eq.mpr (h _ (Test.agrees model t x hrow))
  | typeIs k g =>
    rw [possible]
    cases hrow : row.lookup k with
    | none => rfl
    | some f =>
      obtain ⟨v, read, ok⟩ := model k f (lookup_mem hrow)
      have eq := h _ read
      rw [field_tag ok] at eq
      exact beq_iff_eq.mpr eq
  | negate x ih => exact ih _ h
  | both l r hl hr | either l r hl hr =>
    cases b <;> simp [possible, Observed] at * <;> grind

def select (obs : Observation) (b : Bool) (rows : List Shape) :=
  rows.filter fun row => obs.possible row b

theorem retains_row {r : Shape} {rows : List Shape} {o : Object} {b : Bool}
    {obs : Observation} (mem : r ∈ rows) (model : Models r o) (h : obs.Observed o b) :
    r ∈ obs.select b rows :=
  List.mem_filter.mpr ⟨mem, retains model obs b h⟩

theorem preserves {rows : List Shape} {o : Object} {b : Bool} {obs : Observation}
    (input : InUnion rows o) (h : obs.Observed o b) : InUnion (obs.select b rows) o := by
  obtain ⟨r, mem, model⟩ := input
  exact ⟨r, retains_row mem model h, model⟩

def ofTest : Test → Observation
  | .truth k => .literal (.truth k)
  | .equals k v => .literal (.equals k v)
  | .both l r => .both (ofTest l) (ofTest r)
  | .either l r => .either (ofTest l) (ofTest r)
  | .negate x => .negate (ofTest x)

theorem exact_known (r : Shape) (t : Test) (x b : Bool)
    (knownValue : t.eval (known r) = some x) :
    (ofTest t).possible r b = (x == b) := by
  induction t generalizing x b with
  | equals k v | truth k => rw [ofTest, possible, knownValue]; rfl
  | negate t ih =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp knownValue
    rw [ofTest, possible, ih _ _ hy]
    cases y <;> cases b <;> rfl
  | both l r hl hr | either l r hl hr =>
    rw [Test.eval] at knownValue
    obtain ⟨v, left, right⟩ := Option.bind_eq_some_iff.mp knownValue
    cases v <;> cases b <;> simp [ofTest, possible, hl _ _ left] at right ⊢
    all_goals first | simp [right] | exact hr _ _ right

theorem exact_select {t : Test} {b : Bool} {rows selected : List Shape}
    (ok : t.select b rows = some selected) : (ofTest t).select b rows = selected := by
  induction rows generalizing selected with
  | nil => simp [Test.select] at ok; simp [select, ok]
  | cons r rs ih =>
    rw [Test.select] at ok
    obtain ⟨x, knownValue, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨remaining, hr, h⟩ := Option.bind_eq_some_iff.mp tail
    cases h
    unfold select
    rw [List.filter_cons, exact_known _ _ _ _ knownValue, ← show select (ofTest t) b rs =
      List.filter (fun row => (ofTest t).possible row b) rs from rfl, ih hr]
    simp

end Observation
end Structural

namespace Source.Scalar.Schema
open Structural

theorem observed_field {s : Schema} {x : s.Payload} {k : Key} {v : Primitive.Value}
    {rows : List Shape} {d : Domain} {obs : Observation} {b : Bool}
    (nd : s.distinct = true) (start : s.active x ∈ rows)
    (h : obs.Observed (s.object x) b) (domain : fieldDomain (obs.select b rows) k = some d)
    (read : s.object x k = some v) : v.tag ∈ d.tags :=
  (field_domain_iff domain _).mpr
    ⟨_, Observation.retains_row start (s.active_models x nd).2 h, property_tag nd read⟩

end Source.Scalar.Schema
