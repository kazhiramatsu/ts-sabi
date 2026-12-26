import ScalarOptionalLaws
import EcmaOptionalLaws
import EcmaSource

/- Relate optional access in the typed source interpreter to actual
   untyped chain evaluation. The suffix is required to match only on a
   live string path. In particular a skipped key need not terminate. -/
namespace Source.Scalar.Optional
open Primitive JSText ECMA
open ECMA.Optional

variable {p : ECMA.Program} {ρ : ECMA.Env} {f : Eval.Handler}
  {base key : ECMA.Expr} {slot : Ident} {tail : List Link}
  {receiver : Term Value} {readKey : Term JSNumber}

def Agrees {α : Type} (wrap : α → Value) (term : Term α) (answer : Eval.Answer) : Prop :=
  Allowed term.execute ∧ answer = some (ECMA.observe wrap term.execute)

def NullableText (input : Term Value) : Prop :=
  ∀ v, input.execute = .ok v → v.nullish = true ∨ ∃ s, v = .str s

theorem guarded (next : Units → Term Value)
    (typed : NullableText receiver)
    (ready : Agrees id receiver (Eval.expr p f ρ base))
    (fresh : hygienic (.short slot :: tail) = true)
    (live : ∀ s, receiver.execute = .ok (.str s) →
      Agrees id (next s) (follow p f ρ (some (.ok (.str s))) tail)) :
    Agrees id (optionalText receiver next)
      (Eval.expr p f ρ (lower base (.short slot :: tail))) := by
  unfold Agrees at *
  rw [lower_eq p f ρ base _ fresh, follow, ready.2, execute_optionalText]
  cases h : receiver.execute with
  | error e =>
    have permitted := ready.1
    rw [h] at permitted
    exact ⟨permitted, rfl⟩
  | ok v =>
    rcases typed v h with stop | ⟨s, rfl⟩
    · cases v <;> first | exact ⟨trivial, rfl⟩ | contradiction
    · exact live s h

theorem indexed
    (typed : NullableText receiver)
    (ready : Agrees id receiver (Eval.expr p f ρ base))
    (fresh : avoids slot key = true)
    (live : ∀ s, receiver.execute = .ok (.str s) →
      Agrees Value.num readKey (Eval.expr p f ρ key)) :
    Agrees id (optionalText receiver fun s =>
      Term.unary (Term.binary (Term.ret s) readKey unitAtIndex?) boxOptionalText)
      (Eval.expr p f ρ (lower base [.short slot, .index key])) := by
  refine guarded _ typed ready (by simp [hygienic, unrelated, fresh]) ?_
  intro s success
  obtain ⟨safe, keyOk⟩ := live s success
  unfold Agrees
  rw [Term.execute_unary, Term.execute_binary, Term.execute_ret]
  simp only [follow, Eval.seq, keyOk]
  cases h : readKey.execute with
  | error e =>
    rw [h] at safe
    exact ⟨safe, rfl⟩
  | ok i =>
    refine ⟨trivial, ?_⟩
    change ECMA.native .textIndex [.str s, .num i] = some (.ok (boxOptionalText (unitAtIndex? s i)))
    rw [unitAtIndex_native]
    cases unitAtIndex? s i <;> rfl

def Runs {α : Type} (p : ECMA.Program) (ρ : ECMA.Env)
    (wrap : α → Value) (term : Term α) (e : ECMA.Expr) : Prop :=
  Allowed term.execute ∧ Red p (.eval ρ e []) (ECMA.observe wrap term.execute)

theorem Runs.eventually {α : Type} {wrap : α → Value} {term : Term α} {e : ECMA.Expr}
    (run : Runs p ρ wrap term e) :
    ∃ limit, ∀ n ≥ limit, Agrees wrap term (Eval.expr p (Eval.eval p n) ρ e) := by
  obtain ⟨limit, stable⟩ := run.2.eventually
  exact ⟨limit, fun n enough => ⟨run.1, Eval.run_expr (stable n enough)⟩⟩

theorem Agrees.reduces {α : Type} {wrap : α → Value} {term : Term α} {e : ECMA.Expr}
    {fuel : Nat} (matchEval : Agrees wrap term (Eval.expr p (Eval.eval p fuel) ρ e)) :
    Runs p ρ wrap term e :=
  ⟨matchEval.1, Eval.expr_iff.mpr ⟨fuel, matchEval.2⟩⟩

-- No shared fuel bound is required of the two operands. If the
-- receiver fails or short-circuits, it is the sole premise about runs.
theorem indexed_runs
    (typed : NullableText receiver)
    (ready : Runs p ρ id receiver base)
    (fresh : avoids slot key = true)
    (live : ∀ s, receiver.execute = .ok (.str s) → Runs p ρ Value.num readKey key) :
    Runs p ρ id (optionalText receiver fun s =>
      Term.unary (Term.binary (Term.ret s) readKey unitAtIndex?) boxOptionalText)
      (lower base [.short slot, .index key]) := by
  obtain ⟨a, start⟩ := ready.eventually
  by_cases hit : ∃ s, receiver.execute = .ok (.str s)
  · obtain ⟨s, hit⟩ := hit
    obtain ⟨b, next⟩ := (live s hit).eventually
    exact (indexed typed (start (max a b) (Nat.le_max_left _ _)) fresh
      (fun _ _ => next (max a b) (Nat.le_max_right _ _))).reduces
  · exact (indexed typed (start a (Nat.le_refl a)) fresh
      (fun s h => absurd ⟨s, h⟩ hit)).reduces

end Source.Scalar.Optional
