import Execution

/- A failed implementation has no result to pass to the contract. A contract
   that fails to evaluate and one that returns false are separate verdicts. -/
inductive Verdict where
  | accepted
  | implementation (fault : Fault)
  | contract (fault : Fault)
  | rejected
  deriving DecidableEq

namespace Term
variable {α : Type}

def judge (body : Term α) (post : α → Term Bool) : Verdict :=
  match body.execute with
  | .error f => .implementation f
  | .ok v =>
    match (post v).execute with
    | .error f => .contract f
    | .ok true => .accepted
    | .ok false => .rejected

theorem execute_ok (t : Term α) (v : α) : t.execute = .ok v ↔ t.eval = some v := by
  rw [execute, Outcome.observe_ok, t.preserves]

theorem accepted_iff (body : Term α) (post : α → Term Bool) :
    judge body post = .accepted ↔ Satisfies body post := by
  simp only [Satisfies, ← execute_ok]
  cases hb : body.execute with
  | error f => simp [judge, hb]
  | ok v =>
    cases hp : (post v).execute with
    | error f => simp [judge, hb, hp]
    | ok b => cases b <;> simp [judge, hb, hp]

theorem implementation_iff (body : Term α) (post : α → Term Bool) (f : Fault) :
    judge body post = .implementation f ↔ body.execute = .error f := by
  cases hb : body.execute with
  | error e => simp [judge, hb]
  | ok v =>
    cases hp : (post v).execute with
    | error e => simp [judge, hb, hp]
    | ok b => cases b <;> simp [judge, hb, hp]

theorem contract_iff (body : Term α) (post : α → Term Bool) (f : Fault) :
    judge body post = .contract f ↔ ∃ v, body.eval = some v ∧ (post v).execute = .error f := by
  simp only [← execute_ok]
  cases hb : body.execute with
  | error e => simp [judge, hb]
  | ok v =>
    cases hp : (post v).execute with
    | error e => simp [judge, hb, hp]
    | ok b => cases b <;> simp [judge, hb, hp]

theorem rejected_iff (body : Term α) (post : α → Term Bool) :
    judge body post = .rejected ↔ ∃ v, body.eval = some v ∧ (post v).eval = some false := by
  simp only [← execute_ok]
  cases hb : body.execute with
  | error e => simp [judge, hb]
  | ok v =>
    cases hp : (post v).execute with
    | error e => simp [judge, hb, hp]
    | ok b => cases b <;> simp [judge, hb, hp]

-- Symbolic counterexamples (e.g. an array at the maximum length) can
-- certify the same verdict as a concrete evaluation without enumeration.
theorem failed_body (body : Term α) (post : α → Term Bool) {f : Fault}
    (h : body.out.failure = some f) : judge body post = .implementation f :=
  (implementation_iff body post f).mpr ((Outcome.observe_error _ _).mpr h)

theorem false_post (body : Term α) (post : α → Term Bool)
    (h : body.out.ok = true ∧ (post body.out.value).out.ok = true ∧
         (post body.out.value).out.value = false) : judge body post = .rejected := by
  apply (rejected_iff body post).mpr
  refine ⟨body.out.value, ?_, ?_⟩
  · rw [← Term.preserves, Outcome.run, ite_eq_left h.1]
  · rw [← Term.preserves, Outcome.run, ite_eq_left h.2.1, h.2.2]

end Term
