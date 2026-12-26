import EcmaPureText
import EcmaEvaluate

/- Same values, operators, short-circuit rules, local environments and
   procedure lookup as ECMA.Eval. An unresolved access or an untrusted
   dispatch leaves no evidence. The soundness theorem proves the full
   transition path in the original machine, including abrupt completion. -/
namespace ECMA.Purity.Text
open Primitive

mutual
  def expr (p : Program) (apply : Eval.Handler) (ρ : Env) : Expr → Eval.Answer
    | .lit v => some (.ok v)
    | .var name => (ρ.locals.lookup name).map Except.ok
    | .una op x => Eval.seq (expr p apply ρ x) (unary op)
    | .bin op x y => Eval.seq (expr p apply ρ x) fun a => Eval.right op a (expr p apply ρ y)
    | .cond c x y => Eval.seq (expr p apply ρ c) fun v =>
        if truthy v then expr p apply ρ x else expr p apply ρ y
    | .bind name init body =>
        Eval.seq (expr p apply ρ init) fun v => expr p apply (ρ.push name v) body
    | .prim op es => if permitted op es then args p apply ρ (.prim op) [] es else none
    | .call name es => do
      _root_.guard (ρ.locals.lookup name).isNone
      let f ← resolve p ρ.file ρ.imports name
      args p apply ρ (.direct (some f)) [] es

  def args (p : Program) (apply : Eval.Handler) (ρ : Env) (target : CallTarget)
      (vs : List Value) : List Expr → Eval.Answer
    | [] => if dispatch target vs [] then
        match target with
        | .direct (some f) => apply f vs.reverse
        | .direct none => none
        | .prim op => native op vs.reverse
      else none
    | x :: xs => if dispatch target vs (x :: xs) then
        Eval.seq (expr p apply ρ x) fun v => args p apply ρ target (v :: vs) xs
      else none
end

def eval (p : Program) : Nat → Eval.Handler
  | 0 => fun _ _ => none
  | n + 1 => fun f vs => expr p (eval p n) (f.enter vs) f.body

private def Sound (p : Program) (s : Stack → State) (answer : Eval.Answer) : Prop :=
  ∀ {c}, answer = some c → ∀ {k d}, CleanRun p (resume k c) d → CleanRun p (s k) d

private def Handles (p : Program) (apply : Eval.Handler) : Prop :=
  ∀ f vs, Sound p (fun k => .eval (f.enter vs) f.body k) (apply f vs)

variable {p : Program} {s t : Stack → State} {a : Eval.Answer} {apply : Eval.Handler}

private theorem blocked : Sound p s none := by intro c eq; contradiction

private theorem before (head : ∀ k, Step p (s k) (t k)) (tail : Sound p t a)
    (ok : ∀ k, external p (s k) = false := by intro; rfl) : Sound p s a :=
  fun {_} eq {_ _} rest => .step (ok _) (head _) (tail eq rest)

private theorem returns (v : Value) : Sound p (fun k => .ret v k) (some (.ok v)) := by
  intro c eq
  cases eq
  exact fun h => h

private theorem finish (head : ∀ k c, a = some c → Step p (s k) (resume k c))
    (ok : ∀ k, external p (s k) = false := by intro; rfl) : Sound p s a :=
  fun {_} eq {_ _} tail => .step (ok _) (head _ _ eq) tail

private theorem chain (frame : Frame) (first : Sound p s a) {g : Value → Eval.Answer}
    (rest : ∀ v, Sound p (fun k => .ret v (frame :: k)) (g v)) :
    Sound p (fun k => s (frame :: k)) (Eval.seq a g) := by
  intro c h k d cont
  cases a with
  | none => cases h
  | some result =>
    cases result with
    | ok v => exact first rfl (rest v h cont)
    | error e => cases h; exact first rfl cont

mutual
  private theorem expr_sound (safe : Handles p apply) (ρ : Env) (e : Expr) :
      Sound p (fun k => .eval ρ e k) (expr p apply ρ e) := by
    cases e with
    | lit v => exact before (fun _ => .literal) (returns v)
    | var name =>
      rw [expr]
      cases h : ρ.locals.lookup name with
      | some v =>
        exact before (fun _ => .variableValue h) (returns v) (by simp [external,Purity.external,h])
      | none => exact blocked
    | una op x =>
      rw [expr]
      exact before (fun _ => .unary)
        (chain (.unary op) (expr_sound safe ρ x) fun _ => finish fun _ _ h => .applyUnary h)
    | bin op x y =>
      rw [expr]
      refine before (fun _ => .binary) (chain (.left ρ op y) (expr_sound safe ρ x) ?_)
      intro v
      unfold Eval.right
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
      rw [expr]
      split
      · rename_i ok
        exact before (fun _ => .primitive) (args_sound safe ρ (.prim op) [] es)
          (by simp [external,ok])
      · exact blocked
    | call name es =>
      rw [expr]
      cases localValue : ρ.locals.lookup name with
      | some v => exact blocked
      | none =>
        cases target : resolve p ρ.file ρ.imports name with
        | none => exact blocked
        | some f =>
          exact before (fun _ => .callee localValue target)
            (args_sound safe ρ (.direct (some f)) [] es)
            (by simp [external,Purity.external,localValue,target])

  private theorem args_sound (safe : Handles p apply) (ρ : Env) (f : CallTarget)
      (vs : List Value) (es : List Expr) :
      Sound p (fun k => .args ρ f vs es k) (args p apply ρ f vs es) := by
    cases es with
    | nil =>
      cases f with
      | direct target =>
        cases target with
        | some f => exact before (fun _ => .call) (safe f vs.reverse)
        | none => exact blocked
      | prim op =>
        rw [args]
        split
        · rename_i ok
          exact finish (fun _ _ eq => .applyNative eq) (by simp [external,ok])
        · exact blocked
    | cons x xs =>
      rw [args]
      split
      · rename_i ok
        refine before (fun _ => .nextArg) (chain (.arg ρ f vs xs) (expr_sound safe ρ x) ?_)
          (by simp [external,ok])
        exact fun v => before (fun _ => .saveArg) (args_sound safe ρ f (v :: vs) xs)
      · exact blocked
end

private theorem eval_sound (p : Program) (n : Nat) : Handles p (eval p n) := by
  induction n with
  | zero => exact fun _ _ => blocked
  | succ n ih => exact fun f vs => expr_sound ih (f.enter vs) f.body

theorem red {n : Nat} {f : Proc} {vs : List Value} {c : Completion}
    (done : eval p n f vs = some c) : CleanRun p (start f vs) c := by
  apply eval_sound p n f vs done (k := [])
  cases c with
  | ok => exact .done
  | error => exact .abrupt

end ECMA.Purity.Text
