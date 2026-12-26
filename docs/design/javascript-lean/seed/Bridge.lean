import Core
import ShortCircuit

/- Connect the generic short-circuit rules with M0, without assuming
   anything about JavaScript text or Coq's parser. -/
namespace JsSeed.Bridge

abbrev Answer := ShortCircuit.Out Unit Int Unit

def lift : Outcome → Answer
  | .value i => .ret () i
  | .rangeError => .thrown () ()

def truth (i : Int) := decide (i ≠ 0)
def read (x : Int) (_ : Unit) (e : Expr) := some (lift (run x e))
def get (x : Int) (_ : Unit) (e : Expr) (y : Answer) :=
  ∃ r, Eval x e r ∧ lift r = y

theorem operand (x : Int) (s : Unit) (e : Expr) (o : Answer) :
    get x s e o ↔ read x s e = some o := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp [read, complete hr]
  · intro h
    exact ⟨_, sound x e, Option.some.inj h⟩

theorem run_and (x : Int) (l r : Expr) :
    ShortCircuit.run (read x) truth () .andOp l r =
      some (lift (run x (.andThen l r))) := by
  simp only [ShortCircuit.run, read, run]
  cases h : run x l with
  | rangeError => rfl
  | value i =>
    by_cases hi : i = 0 <;> simp [hi, lift, truth, ShortCircuit.stop]

theorem and_iff (x : Int) (l r : Expr) (o : Outcome) :
    ShortCircuit.Red (get x) truth () (.start .andOp l r) (lift o) ↔
      Eval x (.andThen l r) o := by
  rw [ShortCircuit.run_iff (operand x), run_and, Option.some.injEq]
  constructor
  · intro eq
    have same : run x (.andThen l r) = o := by
      cases h : run x (.andThen l r) <;> cases o <;> simp_all [lift]
    exact same ▸ sound x (.andThen l r)
  · intro h; rw [complete h]

end JsSeed.Bridge
