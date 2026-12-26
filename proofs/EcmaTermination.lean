import EcmaInterpreter

/- A step bound for the direct-call fragment. The bound counts ECMA.Step
   transitions, not time or memory in an implementation of JavaScript.
   It covers both arms of every branch and the full argument list, even
   when actual evaluation stops early. The final check must hold for every
   declaration, including helpers that the entry point never calls. -/
namespace ECMA
open Primitive

namespace Cost

def target (charge : Proc → Nat) : Option Proc → Nat
  | none => 0
  | some f => charge f

mutual
  def expr (p : Program) (charge : Proc → Nat) (file : Ident) (imps : Imports) : Expr → Nat
    | .var _ | .lit _ => 1
    | .una _ e => expr p charge file imps e + 2
    | .bin _ a b => expr p charge file imps a + expr p charge file imps b + 3
    | .cond c a b => expr p charge file imps c +
        max (expr p charge file imps a) (expr p charge file imps b) + 2
    | .bind _ a b => expr p charge file imps a + expr p charge file imps b + 2
    | .prim _ es => arguments p charge file imps es + 2
    | .call name es =>
        arguments p charge file imps es + target charge (resolve p file imps name) + 2

  def arguments (p : Program) (charge : Proc → Nat) (file : Ident) (imps : Imports) :
      List Expr → Nat
    | [] => 0
    | e :: es => expr p charge file imps e + arguments p charge file imps es + 2
end

def body (p : Program) (charge : Proc → Nat) (f : Proc) : Nat :=
  expr p charge f.file f.imports f.body

-- Unfold all potential direct calls to depth p.length. The check below
-- verifies the resulting candidate independently of this choice of depth.
def estimate (p : Program) : Nat → Proc → Nat
  | 0 => fun _ => 0
  | n + 1 => body p (estimate p n)

end Cost

def cost (p : Program) : Proc → Nat := Cost.estimate p p.length

def Bounded (p : Program) : Prop := ∀ f ∈ p, Cost.body p (cost p) f ≤ cost p f

instance (p : Program) : Decidable (Bounded p) := by unfold Bounded; infer_instance

variable {p : Program} {f : Proc} {ρ : Env} {s t : State} {file name : Ident}
    {imps : Imports} {c : Completion} {n : Nat}

theorem resolved_mem (h : resolve p file imps name = some f) : f ∈ p := by
  unfold resolve at h
  split at h
  · exact List.mem_of_find?_eq_some h
  · obtain ⟨_, found, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact List.mem_of_find?_eq_some found

namespace Cost

-- A pending call carries the cost of its body. The call site itself
-- charges the checked upper bound. This way the state invariant works
-- on every stack, even before a particular call target is chosen.
def dispatch (p : Program) : CallTarget → Nat
  | .direct f => target (body p (cost p)) f
  | .prim _ => 0

def pending (p : Program) (ρ : Env) (f : CallTarget) (es : List Expr) :=
  arguments p (cost p) ρ.file ρ.imports es + dispatch p f + 1

def frame (p : Program) : Frame → Nat
  | .unary _ | .right _ _ => 1
  | .left ρ _ b => expr p (cost p) ρ.file ρ.imports b + 2
  | .test ρ a b =>
      max (expr p (cost p) ρ.file ρ.imports a) (expr p (cost p) ρ.file ρ.imports b) + 1
  | .bind ρ _ b => expr p (cost p) ρ.file ρ.imports b + 1
  | .arg ρ f _ es => pending p ρ f es + 1

def stack (p : Program) : Stack → Nat
  | [] => 0
  | h :: tail => frame p h + stack p tail

def state (p : Program) : State → Nat
  | .eval ρ e k => expr p (cost p) ρ.file ρ.imports e + stack p k
  | .ret _ k => stack p k
  | .args ρ f _ es k => pending p ρ f es + stack p k
  | .thrown _ => 0

private theorem positive (h : final s = none) (p : Program) : 0 < state p s := by
  cases s with
  | eval _ e => cases e <;> simp only [state, expr] <;> omega
  | args => simp only [state, pending]; omega
  | ret _ k =>
    cases k with
    | nil => cases h
    | cons top tail => cases top <;> simp only [state, stack, frame] <;> omega
  | thrown => cases h

theorem decreases (h : Bounded p) (step : Step p s t) : state p t < state p s := by
  cases step
  case callee found =>
    have charged := h _ (resolved_mem found)
    simp only [state, pending, expr, found, dispatch, target]
    omega
  case applyNative =>
    cases ‹Completion› <;> simp only [resume, state, pending, dispatch, arguments] <;> omega
  case applyUnary c _ _ => cases c <;> simp only [resume, state, stack, frame] <;> omega
  case applyBinary c _ _ => cases c <;> simp only [resume, state, stack, frame] <;> omega
  all_goals
    simp only [state, stack, frame, expr, pending, dispatch, target, arguments, body, Env.push, Proc.enter]
    omega

end Cost

-- Being stuck is a property of execution, independent of the chosen
-- fuel. An ECMAScript exception is final and therefore cannot be stuck.
inductive Stuck (p : Program) : State → Prop where
  | blocked {s : State} (openState : final s = none) (missing : tick p s = none) : Stuck p s
  | step {s t : State} (head : Step p s t) (tail : Stuck p t) : Stuck p s

theorem unsupported_stuck (h : run p n s = .unsupported) : Stuck p s := by
  induction n generalizing s with
  | zero => rw [run] at h; split at h <;> cases h
  | succ n ih =>
    rw [run] at h
    split at h
    · cases h
    split at h
    · exact .step (tick_step (by assumption)) (ih h)
    · exact .blocked (by assumption) (by assumption)

-- Once evaluation has stopped, more fuel cannot change the outcome,
-- including the case in which no transition is defined.
theorem run_stable (ok : run p n s ≠ .outOfFuel) (later : n ≤ m) :
    run p m s = run p n s := by
  induction n generalizing m s with
  | zero =>
    cases m with
    | zero => rfl
    | succ =>
      rw [run, run]
      rw [run] at ok
      cases hf : final s <;> first | rfl | rw [hf] at ok; exact False.elim (ok rfl)
  | succ n ih =>
    cases m with
    | zero => cases later
    | succ m =>
      rw [run, run]
      rw [run] at ok
      cases hf : final s <;> try rfl
      cases ht : tick p s <;> try rfl
      rw [hf, ht] at ok
      exact ih ok (Nat.le_of_succ_le_succ later)

theorem Bounded.exhaustive (h : Bounded p) (limit : Cost.state p s ≤ n) :
    run p n s ≠ .outOfFuel := by
  induction n generalizing s with
  | zero =>
    rw [run]
    split
    · intro h; cases h
    · have := Cost.positive (p := p) (s := s) (by assumption)
      omega
  | succ n ih =>
    rw [run]
    split
    · intro h; cases h
    split
    · rename_i t ht
      have less := Cost.decreases h (tick_step ht)
      exact ih (s := t) (by omega)
    · intro h; cases h

theorem Bounded.terminates (h : Bounded p) (hf : f ∈ p) (vs : List Value) :
    run p (cost p f) (start f vs) ≠ .outOfFuel := by
  exact h.exhaustive (h f hf)

theorem Bounded.run_iff (h : Bounded p) (hf : f ∈ p) (vs : List Value) :
    run p (cost p f) (start f vs) = .done c ↔ Red p (start f vs) c := by
  refine ⟨run_sound, ?_⟩
  intro reduced
  obtain ⟨n, stable⟩ := reduced.eventually
  rw [← run_stable (h.terminates hf vs) (Nat.le_max_left _ n)]
  exact stable _ (Nat.le_max_right ..)

theorem Bounded.unsupported_iff (h : Bounded p) (hf : f ∈ p) (vs : List Value) :
    run p (cost p f) (start f vs) = .unsupported ↔ ¬ ∃ c, Red p (start f vs) c := by
  simp only [← h.run_iff hf vs]
  have ended := h.terminates hf vs
  cases eq : run p (cost p f) (start f vs) <;> simp_all only [Result.done.injEq,
    reduceCtorEq, not_false_eq_true, exists_eq', exists_const, not_true_eq_false] <;> contradiction

theorem Bounded.invoke_iff (h : Bounded p) (found : findProc p file name = some f)
    (vs : List Value) :
    invoke p (cost p f) file name vs = .done c ↔ Invokes p file name vs c := by
  refine ⟨invoke_sound, ?_⟩
  rintro ⟨g, other, reduced⟩
  obtain rfl := Option.some.inj (found.symm.trans other)
  unfold invoke
  rw [found]
  exact (h.run_iff (List.mem_of_find?_eq_some found) vs).mpr reduced

end ECMA
