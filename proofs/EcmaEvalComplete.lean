import EcmaEvaluate
import EcmaTermination

/- The compositional evaluator spends fuel at procedure entry. The
   transition interpreter spends it at every step. A bound on steps
   therefore suffices for every nested call and the saved continuations. -/
namespace ECMA.Eval
open Primitive

private def More (a b : Answer) : Prop := ∀ ⦃c⦄, a = some c → b = some c

private theorem More.refl (a : Answer) : More a a := by intro _ h; exact h

private theorem More.seq {a b : Answer} {g h : Value → Answer}
    (left : More a b) (right : ∀ v, More (g v) (h v)) :
    More (Eval.seq a g) (Eval.seq b h) := by
  intro c done
  cases a with
  | none => cases done
  | some result =>
    rw [left rfl]
    cases result with
    | error => exact done
    | ok v => exact right v done

private theorem More.right {a b : Answer} (op : Source.Scalar.Binary) (v : Value)
    (h : More a b) : More (Eval.right op v a) (Eval.right op v b) := by
  unfold Eval.right
  cases short op v with
  | none => exact h.seq (fun _ => More.refl _)
  | some keep => cases keep <;> first | exact h | exact More.refl _

private def Extends (f g : Handler) : Prop := ∀ t vs, More (f t vs) (g t vs)

mutual
  private theorem expr_more {f g : Handler} (p : Program) (step : Extends f g)
      (ρ : Env) (e : Expr) : More (expr p f ρ e) (expr p g ρ e) := by
    cases e with
    | lit | var => exact More.refl _
    | una _ a => exact (expr_more p step ρ a).seq (fun _ => More.refl _)
    | bin op a b =>
      exact (expr_more p step ρ a).seq fun v => More.right op v (expr_more p step ρ b)
    | cond c a b =>
      rw [expr, expr]
      apply (expr_more p step ρ c).seq
      intro v
      cases test : truthy v
      · exact expr_more p step ρ b
      · exact expr_more p step ρ a
    | bind x init body =>
      exact (expr_more p step ρ init).seq fun v => expr_more p step (ρ.push x v) body
    | call x es =>
      rw [expr, expr]
      cases ρ.locals.lookup x with
      | some => exact args_more p step ρ (.direct none) [] es
      | none =>
        simp only
        cases resolve p ρ.file ρ.imports x with
        | none => exact More.refl _
        | some t => exact args_more p step ρ (.direct (some t)) [] es
    | prim op es => exact args_more p step ρ (.prim op) [] es

  private theorem args_more {f g : Handler} (p : Program) (step : Extends f g)
      (ρ : Env) (t : CallTarget) (vs : List Value) (es : List Expr) :
      More (args p f ρ t vs es) (args p g ρ t vs es) := by
    cases es with
    | nil =>
      cases t with
      | prim => exact More.refl _
      | direct target =>
        cases target with
        | none => exact More.refl _
        | some fn => exact step fn vs.reverse
    | cons e es =>
      exact (expr_more p step ρ e).seq fun v => args_more p step ρ t (v :: vs) es
end

private theorem deeper (p : Program) (n : Nat) : Extends (eval p n) (eval p (n+1)) := by
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih => exact fun f vs => expr_more p ih (f.enter vs) f.body

private def frame (p : Program) (n : Nat) : Frame → Value → Answer
  | .unary op, v => unary op v
  | .left ρ op rhs, v => right op v (expr p (eval p n) ρ rhs)
  | .right op x, v => binary op x v
  | .test ρ yes no, v => if truthy v then expr p (eval p n) ρ yes
      else expr p (eval p n) ρ no
  | .bind ρ name body, v => expr p (eval p n) (ρ.push name v) body
  | .arg ρ target vs es, v => args p (eval p n) ρ target (v :: vs) es

private def continueWith (p : Program) (n : Nat) : Stack → Answer → Answer
  | [], a => a
  | f :: k, a => continueWith p n k (seq a (frame p n f))

private def answer (p : Program) (n : Nat) : State → Answer
  | .eval ρ e k => continueWith p n k (expr p (eval p n) ρ e)
  | .args ρ f vs es k => continueWith p n k (args p (eval p n) ρ f vs es)
  | .ret v k => continueWith p n k (some (.ok v))
  | .thrown e => some (.error e)

private theorem frame_more (p : Program) (n : Nat) (f : Frame) (v : Value) :
    More (frame p n f v) (frame p (n+1) f v) := by
  cases f with
  | unary | right => exact More.refl _
  | left ρ op b => exact More.right op v (expr_more p (deeper p n) ρ b)
  | test ρ a b =>
    rw [frame, frame]
    cases truthy v
    · exact expr_more p (deeper p n) ρ b
    · exact expr_more p (deeper p n) ρ a
  | bind ρ name body => exact expr_more p (deeper p n) (ρ.push name v) body
  | arg ρ target vs es => exact args_more p (deeper p n) ρ target (v :: vs) es

private theorem continue_more (p : Program) (n : Nat) (k : Stack) {a b : Answer} (h : More a b) :
    More (continueWith p n k a) (continueWith p (n+1) k b) := by
  induction k generalizing a b with
  | nil => exact h
  | cons f _ ih => exact ih (h.seq (frame_more p n f))

private theorem answer_more (p : Program) (n : Nat) (s : State) :
    More (answer p n s) (answer p (n+1) s) := by
  cases s with
  | eval ρ e k => exact continue_more p n k (expr_more p (deeper p n) ρ e)
  | args ρ t vs es k => exact continue_more p n k (args_more p (deeper p n) ρ t vs es)
  | ret _ k => exact continue_more p n k (More.refl _)
  | thrown => exact More.refl _

private theorem thrown (p : Program) (n : Nat) (k : Stack) (e : Error) :
    continueWith p n k (some (.error e)) = some (.error e) := by
  induction k with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem resumed (p : Program) (n : Nat) (k : Stack) (c : Completion) :
    answer p n (resume k c) = continueWith p n k (some c) := by
  cases c with
  | ok => rfl
  | error => exact (thrown ..).symm

variable {p : Program} {s t : State} {n : Nat} {c : Completion}

-- Entering a procedure consumes one layer of call fuel. Other steps
-- preserve the answer at fixed depth whenever that answer is defined.
private theorem back (h : Step p s t) : More (answer p n t) (answer p (n+1) s) := by
  cases h
  case call => exact continue_more p n _ (More.refl _)
  all_goals
    intro c result
    apply answer_more p n _
    try exact result
  all_goals try rw [resumed] at result
  all_goals simp_all only [answer, continueWith, expr, seq, frame, right, args,
    ↓reduceIte, Bool.false_eq_true]
  all_goals cases result; exact thrown ..

private theorem ended (h : final s = some c) : answer p n s = some c := by
  cases s with
  | eval | args => cases h
  | ret v k => cases k <;> cases h; rfl
  | thrown => cases h; rfl

private theorem complete_run (h : run p n s = .done c) : answer p n s = some c := by
  induction n generalizing s with
  | zero =>
    rw [run] at h
    split at h <;> cases h
    exact ended (by assumption)
  | succ n ih =>
    rw [run] at h
    split at h
    · cases h
      exact ended (by assumption)
    split at h
    · exact back (tick_step (by assumption)) (ih h)
    cases h

variable {ρ : Env} {e : Expr} {f : Proc} {vs : List Value}

theorem run_expr (h : run p n (.eval ρ e []) = .done c) : expr p (eval p n) ρ e = some c :=
  complete_run h

theorem run_eval (h : run p n (start f vs) = .done c) : eval p (n+1) f vs = some c :=
  complete_run h

theorem expr_iff :
    Red p (.eval ρ e []) c ↔ ∃ fuel, expr p (eval p fuel) ρ e = some c := by
  constructor
  · intro h
    obtain ⟨fuel, hit⟩ := red_iff.mp h
    exact ⟨fuel, run_expr hit⟩
  · rintro ⟨fuel, hit⟩
    apply expr_sound (eval_sound p fuel) ρ e hit (k := [])
    cases c with
    | ok => exact .done
    | error => exact .abrupt

theorem eval_iff : Red p (start f vs) c ↔ ∃ fuel, eval p fuel f vs = some c := by
  constructor
  · intro h
    obtain ⟨fuel, hit⟩ := red_iff.mp h
    exact ⟨fuel + 1, run_eval hit⟩
  · rintro ⟨_, hit⟩
    exact red hit

theorem stable (h : eval p n f vs = some c) (more : n ≤ m) : eval p m f vs = some c := by
  induction more with
  | refl => exact h
  | step _ ih => exact deeper p _ f vs ih

theorem bounded_iff (bounded : Bounded p) (member : f ∈ p) (vs : List Value) :
    eval p (cost p f + 1) f vs = some c ↔ Red p (start f vs) c :=
  ⟨red, fun h => run_eval ((bounded.run_iff member vs).mpr h)⟩

-- Only after checking the procedure bound may an empty result be
-- classified as unsupported. At a smaller depth it could be a timeout.
theorem unsupported_iff (bounded : Bounded p) (member : f ∈ p) (vs : List Value) :
    eval p (cost p f + 1) f vs = none ↔ run p (cost p f) (start f vs) = .unsupported := by
  rw [bounded.unsupported_iff member vs]
  constructor
  · rintro missing ⟨_, finished⟩
    have hit := (bounded_iff bounded member vs).mpr finished
    rw [missing] at hit
    contradiction
  · intro noRun
    cases h : eval p (cost p f + 1) f vs with
    | none => rfl
    | some c => exact False.elim (noRun ⟨c, red h⟩)

end ECMA.Eval
