import AsyncContractRead

/- Check only the assertion selected by the actual completion. An
   uncaught throw supplies its exact reason to _rejects. A recovered
   exception instead supplies the normal return value to _ensures. -/
namespace ECMA.AsyncFunctions.Contracts
open Objects

def Assertion.Checks (a : Assertion) (xs : List Int) (y : Int) (b : Bool) : Prop :=
  Effect.snapshot a.names (a.args xs y) = xs ++ [y] ∧
    Effect.Evaluates a.names [] (a.args xs y) a.test.expr (.ok (.bool b))

def File.Meets (f : File) (xs : List Int) : Exit → Prop
  | .normal => False
  | .returned n => f.post.Checks xs n true
  | .raised n => ∃ a, f.onReject = some a ∧ a.Checks xs n true

def File.Violated (f : File) (xs : List Int) : Exit → Prop
  | .normal => True
  | .returned n => f.post.Checks xs n false
  | .raised n => f.onReject = none ∨ ∃ a, f.onReject = some a ∧ a.Checks xs n false

variable {a : Assertion} {f : File} {xs : List Int} {y : Int} {b : Bool}

theorem Assertion.agrees (valid : a.Valid xs.length) (y : Int) :
    a.Checks xs y (a.eval xs y) := by
  refine ⟨snapshot_exact valid.1 ?_,Effect.evaluate_sound (a.test.agrees _ valid.2.2)⟩
  simp [valid.2.1]

theorem Assertion.checks_iff (valid : a.Valid xs.length) :
    a.Checks xs y b ↔ a.eval xs y = b := by
  have actual := Assertion.agrees valid y
  constructor
  · intro holds
    simpa using Effect.Evaluates.unique actual.2 holds.2
  · intro eq
    rw [eq] at actual
    exact actual

theorem File.Valid.post (ok : f.Valid) (arity : f.params.length = xs.length) :
    f.post.Valid xs.length := by rw [← arity]; exact ok.2.1

theorem File.Valid.onReject (ok : f.Valid) (arity : f.params.length = xs.length)
    (chosen : f.onReject = some a) : a.Valid xs.length := by
  rw [← arity]
  exact ok.2.2 a (by simp [chosen])

theorem File.Valid.meets (ok : f.Valid) (arity : f.params.length = xs.length) :
    f.Meets xs (f.output xs) ↔ f.judge xs = true := by
  unfold judge
  cases f.output xs with
  | normal => simp [Meets]
  | returned n => exact Assertion.checks_iff (ok.post arity)
  | raised n =>
    cases chosen : f.onReject with
    | none => simp [Meets,chosen]
    | some a =>
      simp [Meets,chosen,Option.any]
      exact Assertion.checks_iff (ok.onReject arity chosen)

theorem File.Valid.violated (ok : f.Valid) (arity : f.params.length = xs.length) :
    f.Violated xs (f.output xs) ↔ f.judge xs = false := by
  unfold judge
  cases f.output xs with
  | normal => simp [Violated]
  | returned n => exact Assertion.checks_iff (ok.post arity)
  | raised n =>
    cases chosen : f.onReject with
    | none => simp [Violated,chosen]
    | some a =>
      simp [Violated,chosen,Option.any]
      exact Assertion.checks_iff (ok.onReject arity chosen)

theorem File.Valid.locals (ok : f.Valid) (arity : f.params.length = xs.length) :
    Effect.snapshot f.params (f.locals xs) = xs := snapshot_exact ok.1 arity

theorem settlement_injective {a b : Exit}
    (same : Promises.Status.settled (exitOutcome a.completion) =
      Promises.Status.settled (exitOutcome b.completion)) : a = b := by
  cases a <;> cases b <;> cases same <;> rfl

end ECMA.AsyncFunctions.Contracts
