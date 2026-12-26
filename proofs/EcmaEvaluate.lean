import EcmaInterpreter

/- A compositional way to prove facts about open expressions. This
   evaluator treats a call as one subproblem, so a proof about a callee
   can be reused at many call sites. Every answer is justified by Step,
   including the order of effects in argument lists and errors that
   discard pending operations. -/
namespace ECMA
open Primitive

namespace Eval

abbrev Answer := Option Completion
abbrev Handler := Proc → List Value → Answer

def seq (a : Answer) (next : Value → Answer) : Answer :=
  match a with
  | some (.ok v) => next v
  | some (.error e) => some (.error e)
  | none => none

def right (op : Source.Scalar.Binary) (a : Value) (b : Answer) : Answer :=
  match short op a with
  | some true => some (.ok a)
  | some false => b
  | none => seq b (binary op a)

mutual
  def expr (p : Program) (apply : Handler) (ρ : Env) : Expr → Answer
    | .lit v => some (.ok v)
    | .var name => match ρ.locals.lookup name with
      | some v => some (.ok v)
      | none => some (.error .referenceError)
    | .una op x => seq (expr p apply ρ x) (unary op)
    | .bin op x y => seq (expr p apply ρ x) fun a => right op a (expr p apply ρ y)
    | .cond c x y => seq (expr p apply ρ c) fun v =>
        if truthy v then expr p apply ρ x else expr p apply ρ y
    | .bind name init body => seq (expr p apply ρ init) fun v => expr p apply (ρ.push name v) body
    | .prim op es => args p apply ρ (.prim op) [] es
    | .call name es =>
      match ρ.locals.lookup name with
      | some _ => args p apply ρ (.direct none) [] es
      | none => match resolve p ρ.file ρ.imports name with
        | none => some (.error .referenceError)
        | some f => args p apply ρ (.direct (some f)) [] es

  def args (p : Program) (apply : Handler) (ρ : Env) (target : CallTarget) (vs : List Value) :
      List Expr → Answer
    | [] => match target with
      | .direct (some f) => apply f vs.reverse
      | .direct none => some (.error .typeError)
      | .prim op => native op vs.reverse
    | x :: xs => seq (expr p apply ρ x) fun v => args p apply ρ target (v :: vs) xs
end

private theorem native_args (p : Program) (apply : Handler) (ρ : Env)
    (op : Intrinsic) (done vs : List Value) :
    args p apply ρ (.prim op) done (vs.map Expr.lit) = native op (done.reverse ++ vs) := by
  induction vs generalizing done with
  | nil => rw [List.map_nil, args, List.append_nil]
  | cons v vs ih =>
    simp only [List.map_cons, args, expr, seq, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem native_literals (p : Program) (apply : Handler) (ρ : Env)
    (op : Intrinsic) (vs : List Value) :
    expr p apply ρ (.prim op (vs.map Expr.lit)) = native op vs := by
  rw [expr, native_args]
  rfl

-- Literal arguments need no assumption about a handler for user calls.
theorem native_iff (p : Program) (apply : Handler) (ρ : Env)
    (op : Intrinsic) (vs : List Value) (c : Completion) :
    expr p apply ρ (.prim op (vs.map Expr.lit)) = some c ↔
      Red p (.eval ρ (.prim op (vs.map Expr.lit)) []) c := by
  rw [native_literals, native_red_iff]

def eval (p : Program) : Nat → Handler
  | 0 => fun _ _ => none
  | n + 1 => fun f vs => expr p (eval p n) (f.enter vs) f.body

-- A successful local derivation is reusable with *every* continuation,
-- even one that later reacts to a value by throwing an exception.
def Sound (p : Program) (s : Stack → State) (answer : Answer) : Prop :=
  ∀ {c}, answer = some c → ∀ {k d}, Red p (resume k c) d → Red p (s k) d

def Handles (p : Program) (apply : Handler) : Prop :=
  ∀ f vs, Sound p (fun k => .eval (f.enter vs) f.body k) (apply f vs)

variable {p : Program} {s t : Stack → State} {a : Answer} {apply : Handler}

theorem before (head : ∀ k, Step p (s k) (t k)) (tail : Sound p t a) : Sound p s a :=
  fun {_} eq {_ _} rest => .step (head _) (tail eq rest)

theorem returns (v : Value) : Sound p (fun k => .ret v k) (some (.ok v)) := by
  intro c eq; cases eq; exact fun h => h

theorem raises (e : Error) : Sound p (fun _ => .thrown e) (some (.error e)) := by
  intro c eq; cases eq; exact fun h => h

theorem finish (head : ∀ k c, a = some c → Step p (s k) (resume k c)) :
    Sound p s a :=
  fun {_} eq {_ _} tail => .step (head _ _ eq) tail

theorem chain (frame : Frame) (first : Sound p s a) {g : Value → Answer}
    (rest : ∀ v, Sound p (fun k => .ret v (frame :: k)) (g v)) :
    Sound p (fun k => s (frame :: k)) (seq a g) := by
  intro c h k d cont
  cases a with
  | none => cases h
  | some result =>
    cases result with
    | ok v => exact first rfl (rest v h cont)
    | error e =>
      cases h
      exact first rfl cont

mutual
  theorem expr_sound (safe : Handles p apply) (ρ : Env) (e : Expr) :
      Sound p (fun k => .eval ρ e k) (expr p apply ρ e) := by
    cases e with
    | lit v => exact before (fun _ => .literal) (returns v)
    | var name =>
      rw [expr]
      cases h : ρ.locals.lookup name with
      | some v => exact before (fun _ => .variableValue h) (returns v)
      | none => exact before (fun _ => .unbound h) (raises .referenceError)
    | una op x =>
      rw [expr]
      exact before (fun _ => .unary)
        (chain (.unary op) (expr_sound safe ρ x) fun _ => finish fun _ _ h => .applyUnary h)
    | bin op x y =>
      rw [expr]
      refine before (fun _ => .binary) (chain (.left ρ op y) (expr_sound safe ρ x) ?_)
      intro v
      unfold right
      cases h : short op v with
      | none =>
        exact before (fun _ => .eager h)
          (chain (.right op v) (expr_sound safe ρ y) fun _ => finish fun _ _ eq => .applyBinary eq)
      | some b =>
        cases b with
        | true => exact before (fun _ => .keep h) (returns v)
        | false => exact before (fun _ => .takeRight h) (expr_sound safe ρ y)
    | cond test yes no =>
      rw [expr]
      refine before (fun _ => .condition) (chain (.test ρ yes no) (expr_sound safe ρ test) ?_)
      intro v
      cases h : truthy v with
      | true => exact before (fun _ => .yes h) (expr_sound safe ρ yes)
      | false => exact before (fun _ => .no h) (expr_sound safe ρ no)
    | bind name init body =>
      rw [expr]
      refine before (fun _ => .init) (chain (.bind ρ name body) (expr_sound safe ρ init) ?_)
      exact fun v => before (fun _ => .extend) (expr_sound safe (ρ.push name v) body)
    | prim op es =>
      exact before (fun _ => .primitive) (args_sound safe ρ (.prim op) [] es)
    | call name es =>
      rw [expr]
      cases localValue : ρ.locals.lookup name with
      | some v =>
        exact before (fun _ => .shadow localValue) (args_sound safe ρ (.direct none) [] es)
      | none =>
        simp only
        cases target : resolve p ρ.file ρ.imports name with
        | none => exact before (fun _ => .unresolved localValue target) (raises .referenceError)
        | some f =>
          exact before (fun _ => .callee localValue target) (args_sound safe ρ (.direct (some f)) [] es)

  theorem args_sound (safe : Handles p apply) (ρ : Env) (f : CallTarget)
      (vs : List Value) (es : List Expr) :
      Sound p (fun k => .args ρ f vs es k) (args p apply ρ f vs es) := by
    cases es with
    | nil =>
      cases f with
      | direct target =>
        cases target with
        | some f => exact before (fun _ => .call) (safe f vs.reverse)
        | none => exact before (fun _ => .notCallable) (raises .typeError)
      | prim op => exact finish fun _ _ h => .applyNative h
    | cons x xs =>
      rw [args]
      refine before (fun _ => .nextArg) (chain (.arg ρ f vs xs) (expr_sound safe ρ x) ?_)
      exact fun v => before (fun _ => .saveArg) (args_sound safe ρ f (v :: vs) xs)
end

theorem eval_sound (p : Program) (n : Nat) : Handles p (eval p n) := by
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih => exact fun f vs => expr_sound ih (f.enter vs) f.body

theorem red {n : Nat} {f : Proc} {vs : List Value} {c : Completion}
    (done : eval p n f vs = some c) : Red p (start f vs) c := by
  apply eval_sound p n f vs done (k := [])
  cases c with
  | ok => exact .done
  | error => exact .abrupt

theorem invokes {n : Nat} {f : Proc} {vs : List Value} {c : Completion}
    (found : findProc p file name = some f)
    (done : eval p n f vs = some c) : Invokes p file name vs c :=
  ⟨f, found, red done⟩

end Eval
end ECMA
