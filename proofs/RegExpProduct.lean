import RegExpLook
import RegExpCase

namespace ECMA.RegExp
open JSText

/- A query tests a fresh, unmodified non-global, non-sticky RegExp against
   its string argument, and may invert the result. -/
structure Query where
  pattern : Look
  negated : Bool
  unicode : Bool := false
  multiline : Bool := false
  project : Bool := false
  deriving DecidableEq, Repr

def Query.test (q : Query) (xs : Units) : Bool := q.pattern.testWith q.unicode q.multiline (Case.input q.project xs) != q.negated

def Query.Executes (q : Query) (xs : Units) (out : Bool) : Prop :=
  (out ≠ q.negated ↔ q.pattern.Hit q.multiline (decode q.unicode (Case.input q.project xs)))

theorem Query.executes (q : Query) (xs : Units) (out : Bool) :
    q.Executes xs out ↔ q.test xs = out := by
  rw [Executes, ← Look.testWith_iff, test]
  cases out <;> cases q.negated <;> cases q.pattern.testWith q.unicode q.multiline (Case.input q.project xs) <;> decide

structure Pair where
  lhs : State
  rhs : State
  invertLeft : Bool
  invertRight : Bool
  projectLeft : Bool
  projectRight : Bool
  deriving DecidableEq, Repr

def compareQueries (q r : Query) : Pair :=
  ⟨q.pattern.initialWith q.unicode q.multiline, r.pattern.initialWith r.unicode r.multiline, q.negated, r.negated,
    q.project,r.project⟩

def Pair.step (s : Pair) (u : UInt16) : Pair :=
  if s.projectLeft || s.projectRight then
    {s with lhs := s.lhs.step (Case.unit s.projectLeft u), rhs := s.rhs.step (Case.unit s.projectRight u)}
  else {s with lhs := s.lhs.step u, rhs := s.rhs.step u}

theorem Pair.step_eq (s : Pair) (u : UInt16) : s.step u =
    {s with lhs := s.lhs.step (Case.unit s.projectLeft u), rhs := s.rhs.step (Case.unit s.projectRight u)} := by
  cases s with
  | mk l r a b p q => cases p <;> cases q <;> rfl

def Pair.walk (s : Pair) (xs : Units) : Pair := xs.foldl step s

def Pair.bad (s : Pair) : Bool :=
  (s.lhs.accept != s.invertLeft) != (s.rhs.accept != s.invertRight)

def Pair.alphabet (s : Pair) : Units := representatives (Case.cuts s.projectLeft s.lhs.cuts ++ Case.cuts s.projectRight s.rhs.cuts)

def Pair.Fails (s : Pair) (xs : Units) : Prop := (s.walk xs).bad = true

def Pair.Shortest (s : Pair) (xs : Units) : Prop :=
  s.Fails xs ∧ ∀ ys, s.Fails ys → xs.length ≤ ys.length

theorem Pair.covers (s : Pair) (u : UInt16) :
    ∃ v ∈ s.alphabet, s.step u = s.step v := by
  obtain ⟨v, mem, h⟩ := representative u (Case.cuts s.projectLeft s.lhs.cuts ++ Case.cuts s.projectRight s.rhs.cuts)
  exact ⟨v, mem, by rw [step_eq, step_eq, s.lhs.step_congr (Case.unit_congr h.left),
    s.rhs.step_congr (Case.unit_congr h.right)]⟩

theorem Pair.walk_fields (s : Pair) (xs : Units) :
    s.walk xs = {s with
      lhs := s.lhs.walk (Case.input s.projectLeft xs)
      rhs := s.rhs.walk (Case.input s.projectRight xs)} := by
  induction xs generalizing s with
  | nil => simp [Case.input]; rfl
  | cons u xs ih =>
      change (s.step u).walk xs = _
      rw [Case.input_cons,Case.input_cons, ih, step_eq]
      rfl

theorem Pair.walk_append (s : Pair) (xs ys : Units) :
    s.walk (xs ++ ys) = (s.walk xs).walk ys := List.foldl_append

theorem compare_iff (q r : Query) (xs : Units) :
    (compareQueries q r).Fails xs ↔ q.test xs ≠ r.test xs := by
  rw [Pair.Fails, Pair.walk_fields]
  simp only [Pair.bad, compareQueries, Query.test, Look.testWith, bne_iff_ne]

theorem Pair.shortest_exists (s : Pair) (xs : Units) (failed : s.Fails xs) :
    ∃ ys, s.Shortest ys := by
  generalize bound : xs.length = n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      by_cases minimal : ∀ ys, s.Fails ys → xs.length ≤ ys.length
      · exact ⟨xs, failed, minimal⟩
      · have shorter : ∃ ys, s.Fails ys ∧ ys.length < xs.length := by
          apply Classical.byContradiction
          intro blocked
          exact minimal fun ys h => Nat.le_of_not_gt fun lt => blocked ⟨ys,h,lt⟩
        obtain ⟨ys, h, lt⟩ := shorter
        exact ih ys.length (bound ▸ lt) ys h rfl

end ECMA.RegExp
