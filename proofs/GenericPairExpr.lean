import GenericPair
import GenericFunctionExpr

/- A machine observation names an input slot and the symbolic value
   computed from it. Each single-input test reuses the unary proof.
   Mixed conditions keep the actual payload chosen by short circuiting.
   All alternatives are inspected, even when the condition is constant. -/
namespace ECMA.GenericPairs.Machine
open ECMA.Assertions (Input)
open ECMA.Overloads (Returned)
open Primitive (Value)
open Source.Scalar (Binary)

structure Symbolic where
  source : Side
  descriptor : Returned
  deriving DecidableEq

def Symbolic.raw (side : Side) : Symbolic := ⟨side, .argument⟩

def Symbolic.input (r : Symbolic) (x y : Input) := r.descriptor.value (r.source.pick x y)

def Symbolic.value (r : Symbolic) (x y : Value) :=
  Overloads.Machine.value (r.source.pick x y) r.descriptor

theorem Symbolic.exact (r : Symbolic) (x y : Value) :
    r.input (.prim x) (.prim y) = .prim (r.value x y) := by
  obtain ⟨side, descriptor⟩ := r
  cases side <;> exact (Overloads.Machine.value_exact _ _).symm

private theorem stable_truth (r : Symbolic) (x y : Input) :
    (r.input x.sample.value y.sample.value).truth = (r.input x y).truth := by
  obtain ⟨k, d⟩ := r
  cases d <;> first | rfl | (cases k <;> exact Input.sample_truth _)

private theorem stable_missing (r : Symbolic) (x y : Input) :
    (r.input x.sample.value y.sample.value).missing .either = (r.input x y).missing .either := by
  obtain ⟨k, d⟩ := r
  cases d <;> first | rfl | (cases k <;> exact Input.sample_missing _ _)

private def atom (s : Script) (x y : Input) (e : Expr) : Option Symbolic :=
  match Overloads.Machine.analyze s.first x e with
  | some result => some ⟨.left, result⟩
  | none => (Overloads.Machine.analyze s.second y e).map fun result => ⟨.right, result⟩

private theorem atom_stable (s : Script) (x y : Input) (e : Expr) :
    atom s x.sample.value y.sample.value e = atom s x y e := by
  simp only [atom, Overloads.Machine.stable]

private theorem atom_sound {s : Script} {x y : Value} {ρ : Env} {r : Symbolic}
    (p : Program) (h : Eval.Handler) (first : ρ.locals.lookup s.first = some x)
    (second : ρ.locals.lookup s.second = some y) (e : Expr)
    (ok : atom s (.prim x) (.prim y) e = some r) :
    Eval.expr p h ρ e = some (.ok (r.value x y)) := by
  unfold atom at ok
  split at ok
  · cases ok
    exact Overloads.Machine.sound p h first e (by assumption)
  · obtain ⟨_, seen, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact Overloads.Machine.sound p h second e seen

private inductive Choice where
  | and | or | coalesce

private def choice : Binary → Option Choice
  | .andOp => some .and
  | .orOp => some .or
  | .coalesce => some .coalesce
  | _ => none

private def Choice.pick (x y : Input) (a b : Symbolic) : Choice → Symbolic
  | .and => if (a.input x y).truth then b else a
  | .or => if (a.input x y).truth then a else b
  | .coalesce => if (a.input x y).missing .either then b else a

private theorem Choice.stable (c : Choice) (x y : Input) (a b : Symbolic) :
    c.pick x.sample.value y.sample.value a b = c.pick x y a b := by
  cases c <;> simp only [pick, stable_truth, stable_missing]

private theorem Choice.sound {op : Binary} {c : Choice} (ok : choice op = some c)
    (x y : Value) (a b : Symbolic) :
    Eval.right op (a.value x y) (some (.ok (b.value x y))) =
      some (.ok ((c.pick (.prim x) (.prim y) a b).value x y)) := by
  cases op with
  | andOp | orOp =>
    cases ok
    simp only [pick, Symbolic.exact, Assertions.Input.truth]
    cases eq : truthy (a.value x y) <;> simp [Eval.right, short, eq]
  | coalesce =>
    cases ok
    simp only [pick, Symbolic.exact, Assertions.Input.missing]
    cases eq : a.value x y <;> simp [Eval.right, short, eq, Primitive.Value.nullish]
  | _ => cases ok

def analyze (s : Script) (x y : Input) : Expr → Option Symbolic
  | .una op a =>
    if op == .not then do
      let test ← analyze s x y a
      return ⟨.left, .bool (!(test.input x y).truth)⟩
    else atom s x y (.una op a)
  | .bin op a b =>
    match choice op with
    | none => atom s x y (.bin op a b)
    | some c => do
      let l ← analyze s x y a
      let r ← analyze s x y b
      return c.pick x y l r
  | .cond c a b => do
    let test ← analyze s x y c
    let yes ← analyze s x y a
    let no ← analyze s x y b
    return if (test.input x y).truth then yes else no
  | e => atom s x y e

theorem stable (s : Script) (x y : Input) (e : Expr) :
    analyze s x.sample.value y.sample.value e = analyze s x y e := by
  cases e with
  | una op a => simp only [analyze, stable s x y a, stable_truth, atom_stable]
  | bin op a b =>
    simp only [analyze, stable s x y a, stable s x y b, Choice.stable, atom_stable]
  | cond c a b =>
    simp only [analyze, stable s x y c, stable s x y a, stable s x y b, stable_truth]
  | _ => exact atom_stable _ _ _ _

theorem sound {s : Script} {x y : Value} {ρ : Env} {r : Symbolic}
    (p : Program) (h : Eval.Handler) (first : ρ.locals.lookup s.first = some x)
    (second : ρ.locals.lookup s.second = some y) (e : Expr)
    (ok : analyze s (.prim x) (.prim y) e = some r) :
    Eval.expr p h ρ e = some (.ok (r.value x y)) := by
  cases e with
  | una op a =>
    rw [analyze] at ok
    split at ok
    · rename_i hit
      obtain rfl := beq_iff_eq.mp hit
      obtain ⟨_, seen, done⟩ := Option.bind_eq_some_iff.mp ok
      obtain rfl := Option.some.inj done
      rw [Eval.expr, sound p h first second a seen]
      simp only [Symbolic.exact]
      rfl
    · exact atom_sound p h first second _ ok
  | bin op a b =>
    rw [analyze] at ok
    split at ok
    · exact atom_sound p h first second _ ok
    · rename_i c picked
      obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r, right, done⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj done
      rw [Eval.expr, sound p h first second a left, sound p h first second b right]
      exact Choice.sound picked x y l r
  | cond c a b =>
    obtain ⟨test, guard, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨yes, left, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨no, right, done⟩ := Option.bind_eq_some_iff.mp tail
    obtain rfl := Option.some.inj done
    rw [Eval.expr, sound p h first second c guard, sound p h first second a left,
      sound p h first second b right]
    simp only [Eval.seq, Symbolic.exact, Assertions.Input.truth]
    split <;> rfl
  | _ => exact atom_sound p h first second _ ok

def accepts (s : Script) (f : Proc) : Bool :=
  f.file == [] && f.exported && f.name == s.name && f.params == [s.first, s.second] &&
    decide (s.first ≠ s.second) && observations.all fun o =>
      analyze s o.1.value o.2.value f.body == some (.raw (s.body.run o.1.value o.2.value))

variable {s : Script} {f : Proc}

theorem accepts_info (ok : accepts s f = true) :
    f.file = [] ∧ f.exported = true ∧ f.name = s.name ∧ f.params = [s.first, s.second] ∧
    s.first ≠ s.second ∧
    ∀ x y, analyze s x y f.body = some (.raw (s.body.run x y)) := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨file, pub⟩, name⟩, params⟩, distinct⟩, body⟩ := ok
  refine ⟨file, pub, name, params, distinct, fun x y => ?_⟩
  have h := body (x.sample, y.sample) (observed _)
  simpa only [stable, Body.stable] using h

def result (s : Script) (x y : Value) := (s.body.run (.prim x) (.prim y)).pick x y

theorem result_exact (s : Script) (x y : Value) :
    Input.prim (result s x y) = s.execute (.prim x) (.prim y) := by
  unfold result Script.execute
  cases s.body.run (.prim x) (.prim y) <;> rfl

theorem accepts_eval (ok : accepts s f = true) (p : Program) (x y : Value) :
    Eval.eval p 1 f [x, y] = some (.ok (result s x y)) := by
  obtain ⟨_, _, _, params, distinct, eval⟩ := accepts_info ok
  have one : (f.enter [x, y]).locals.lookup s.first = some x := by
    simp [Proc.enter, params, parameters]
  have two : (f.enter [x, y]).locals.lookup s.second = some y := by
    simp [Proc.enter, params, parameters, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
  exact sound p (Eval.eval p 0) one two f.body (eval (.prim x) (.prim y))

theorem accepts_red (ok : accepts s f = true) (p : Program) (x y : Value) :
    Red p (start f [x, y]) (.ok (result s x y)) := Eval.red (accepts_eval ok p x y)

end ECMA.GenericPairs.Machine
