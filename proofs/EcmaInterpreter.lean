import EcmaRules

/- An executable interpreter in the spirit of JSRef. A fuel limit is a
   limit on a particular attempt to evaluate the program. It is not a
   bound on the inputs or an ECMAScript exception. -/
namespace ECMA
open Primitive

def tick (p : Program) : State → Option State
  | .eval ρ e k =>
    match e with
    | .lit v => some (.ret v k)
    | .var name => match ρ.locals.lookup name with
      | some v => some (.ret v k)
      | none => some (.thrown .referenceError)
    | .una op a => some (.eval ρ a (.unary op :: k))
    | .bin op a b => some (.eval ρ a (.left ρ op b :: k))
    | .cond c a b => some (.eval ρ c (.test ρ a b :: k))
    | .bind x a b => some (.eval ρ a (.bind ρ x b :: k))
    | .prim op args => some (.args ρ (.prim op) [] args k)
    | .call name args =>
      match ρ.locals.lookup name with
      | some _ => some (.args ρ (.direct none) [] args k)
      | none => match resolve p ρ.file ρ.imports name with
        | some f => some (.args ρ (.direct (some f)) [] args k)
        | none => some (.thrown .referenceError)
  | .ret v (frame :: k) =>
    match frame with
    | .unary op => (unary op v).map (resume k)
    | .left ρ op b => match short op v with
      | some true => some (.ret v k)
      | some false => some (.eval ρ b k)
      | none => some (.eval ρ b (.right op v :: k))
    | .right op a => (binary op a v).map (resume k)
    | .test ρ yes no => some (.eval ρ (if truthy v then yes else no) k)
    | .bind ρ name body => some (.eval (ρ.push name v) body k)
    | .arg ρ f done rest => some (.args ρ f (v :: done) rest k)
  | .args ρ f vs (a :: es) k => some (.eval ρ a (.arg ρ f vs es :: k))
  | .args _ (.prim op) vs [] k => (native op vs.reverse).map (resume k)
  | .args _ (.direct none) _ [] _ => some (.thrown .typeError)
  | .args _ (.direct (some f)) vs [] k => some (.eval (f.enter vs.reverse) f.body k)
  | .ret _ [] | .thrown _ => none

def final : State → Option Completion
  | .ret v [] => some (.ok v)
  | .thrown e => some (.error e)
  | _ => none

inductive Result where
  | done (c : Completion)
  | outOfFuel
  | unsupported

def run (p : Program) : Nat → State → Result
  | 0, s => match final s with
    | some c => .done c
    | none => .outOfFuel
  | n + 1, s => match final s with
    | some c => .done c
    | none => match tick p s with
      | some t => run p n t
      | none => .unsupported

def invoke (p : Program) (fuel : Nat) (file name : Ident) (vs : List Value) : Result :=
  match findProc p file name with
  | some f => run p fuel (start f vs)
  | none => .unsupported

variable {p : Program} {s t : State} {c : Completion} {n : Nat}

theorem Step.tick_eq (h : Step p s t) : tick p s = some t := by
  cases h <;> simp_all only [tick, Option.map_some, Bool.false_eq_true, ↓reduceIte]

theorem Step.incomplete (h : Step p s t) : final s = none := by
  cases h <;> rfl

theorem tick_step (h : tick p s = some t) : Step p s t := by
  cases s with
  | thrown => cases h
  | args ρ target done rest k =>
    cases rest with
    | cons => cases h; exact .nextArg
    | nil =>
      cases target with
      | direct f =>
        cases f with
        | none => cases h; exact .notCallable
        | some => cases h; exact .call
      | prim op =>
        obtain ⟨_, eq, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .applyNative eq
  | eval ρ e k =>
    cases e with
    | lit => cases h; exact .literal
    | var x =>
      simp only [tick] at h
      split at h <;> cases h
      · exact .variableValue (by assumption)
      · exact .unbound (by assumption)
    | una => cases h; exact .unary
    | bin => cases h; exact .binary
    | cond => cases h; exact .condition
    | bind => cases h; exact .init
    | prim => cases h; exact .primitive
    | call name args =>
      simp only [tick] at h
      split at h
      · cases h; exact .shadow (by assumption)
      split at h <;> cases h
      · exact .callee (by assumption) (by assumption)
      · exact .unresolved (by assumption) (by assumption)
  | ret v stack =>
    cases stack with
    | nil => cases h
    | cons frame k =>
      cases frame with
      | unary =>
        obtain ⟨_, eq, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .applyUnary eq
      | left =>
        simp only [tick] at h
        split at h <;> cases h
        · exact .keep (by assumption)
        · exact .takeRight (by assumption)
        · exact .eager (by assumption)
      | right =>
        obtain ⟨_, eq, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .applyBinary eq
      | test =>
        cases hv : truthy v <;> simp only [tick, hv, Bool.false_eq_true, ↓reduceIte] at h <;> cases h
        · exact .no hv
        · exact .yes hv
      | bind => cases h; exact .extend
      | arg => cases h; exact .saveArg

theorem step_iff : Step p s t ↔ tick p s = some t := ⟨Step.tick_eq, tick_step⟩

theorem Step.unique (a : Step p s t) (b : Step p s u) : t = u :=
  Option.some.inj (a.tick_eq.symm.trans b.tick_eq)

theorem final_red (p : Program) (h : final s = some c) : Red p s c := by
  cases s with
  | eval | args => cases h
  | ret v stack => cases stack <;> cases h; exact .done
  | thrown => cases h; exact .abrupt

theorem run_sound (h : run p n s = .done c) : Red p s c := by
  induction n generalizing s with
  | zero =>
    rw [run] at h
    split at h <;> cases h
    exact final_red p (by assumption)
  | succ n ih =>
    rw [run] at h
    split at h
    · cases h; exact final_red p (by assumption)
    split at h
    · exact .step (tick_step (by assumption)) (ih h)
    cases h

theorem Red.eventually (h : Red p s c) : ∃ k, ∀ n ≥ k, run p n s = .done c := by
  induction h with
  | done => exact ⟨0, fun n _ => by cases n <;> rfl⟩
  | abrupt => exact ⟨0, fun n _ => by cases n <;> rfl⟩
  | step head _ ih =>
    obtain ⟨m, stable⟩ := ih
    refine ⟨m + 1, ?_⟩
    rintro (_ | n) hn
    · cases hn
    · rw [run, head.incomplete, head.tick_eq]
      exact stable n (Nat.le_of_succ_le_succ hn)

theorem red_iff : Red p s c ↔ ∃ n, run p n s = .done c := by
  constructor
  · intro h; obtain ⟨k, all⟩ := h.eventually; exact ⟨k, all k (Nat.le_refl k)⟩
  · rintro ⟨_, h⟩; exact run_sound h

theorem Red.unique (a : Red p s c) (b : Red p s d) : c = d := by
  obtain ⟨m, x⟩ := a.eventually
  obtain ⟨n, y⟩ := b.eventually
  exact Result.done.inj ((x _ (Nat.le_max_left m n)).symm.trans (y _ (Nat.le_max_right m n)))

-- A defined first step is forced in every complete execution.
theorem Step.red_iff (step : Step p s t) : Red p s c ↔ Red p t c := by
  refine ⟨?_, fun tail => .step step tail⟩
  intro run
  cases run with
  | done | abrupt => cases step
  | step head tail =>
    cases step.unique head
    exact tail

private theorem resume_empty (p : Program) (c : Completion) : Red p (resume [] c) c := by
  cases c with
  | ok => exact .done
  | error => exact .abrupt

-- The stack holds earlier arguments in reverse order. At dispatch the
-- argument order must agree with the source, even when some are ignored.
private theorem native_args_iff (ρ : Env) (op : Intrinsic) (done vs : List Value) :
    Red p (.args ρ (.prim op) done (vs.map Expr.lit) []) c ↔
      native op (done.reverse ++ vs) = some c := by
  induction vs generalizing done with
  | nil =>
    rw [List.map_nil, List.append_nil]
    constructor
    · intro run
      cases run with
      | step head tail =>
        cases head with
        | applyNative result =>
          have eq := (resume_empty p _).unique tail
          exact eq ▸ result
    · intro result
      exact .step (.applyNative result) (resume_empty p c)
  | cons v vs ih =>
    rw [List.map_cons, Step.nextArg.red_iff, Step.literal.red_iff, Step.saveArg.red_iff, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem native_red_iff (ρ : Env) (op : Intrinsic) (vs : List Value) :
    Red p (.eval ρ (.prim op (vs.map Expr.lit)) []) c ↔ native op vs = some c := by
  rw [Step.primitive.red_iff, native_args_iff]
  rfl

theorem invoke_sound {file name : Ident} {vs : List Value}
    (h : invoke p n file name vs = .done c) : Invokes p file name vs c := by
  unfold invoke at h
  split at h
  · exact ⟨_, by assumption, run_sound h⟩
  cases h

theorem Invokes.unique {file name : Ident} {vs : List Value}
    (a : Invokes p file name vs c) (b : Invokes p file name vs d) : c = d := by
  obtain ⟨f, same, ha⟩ := a
  obtain ⟨g, other, hb⟩ := b
  obtain rfl := Option.some.inj (same.symm.trans other)
  exact ha.unique hb

end ECMA
