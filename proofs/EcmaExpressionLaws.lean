import EcmaStringLaws
import EcmaSequences
import SourceTemplate

/- ECMA-262 §13.16.1. A sequence evaluates each operand through GetValue,
   stops at the first exception, and returns only the final value. -/
namespace ECMA.Sequences
open Primitive TextMethods

inductive Computes (p : Program) (ρ : Env) : List Expr → Completion → Prop where
  | last (endValue : Red p (.eval ρ e []) c) : Computes p ρ [e] c
  | fail (error : Red p (.eval ρ e []) (.error err)) : Computes p ρ (e :: es) (.error err)
  | next (first : Red p (.eval ρ e []) (.ok v)) (rest : Computes p ρ es c) :
      Computes p ρ (e :: es) c

variable {p : Program} {ρ : Env} {es : List Expr} {e : Expr} {c : Completion}
  {result : Except Error (List Value)}

private theorem discard (v : Value) (h : Arguments p ρ (e :: es) result) :
    dispatch .sequence [] (result.map (v :: ·)) = dispatch .sequence [] result := by
  cases h with
  | abrupt => rfl
  | @next _ _ _ answer _ _ =>
    cases answer <;> rfl

private theorem collect (args : Arguments p ρ es result)
    (last : dispatch .sequence [] result = some c) : Computes p ρ es c := by
  induction args with
  | nil => cases last
  | abrupt failure => cases last; exact .fail failure
  | @next e v tail answer head rest ih =>
    cases tail with
    | nil => cases rest; cases last; exact .last head
    | cons => rw [discard v rest] at last; exact .next head (ih last)

private theorem run (h : Computes p ρ es c) :
    ∃ result, Arguments p ρ es result ∧ dispatch .sequence [] result = some c := by
  induction h with
  | @last e c step =>
    cases c with
    | error => exact ⟨_, .abrupt step, rfl⟩
    | ok => exact ⟨_, .next step .nil, rfl⟩
  | fail failure => exact ⟨_, .abrupt failure, rfl⟩
  | @next e v tail c head rest ih =>
    obtain ⟨answer, args, last⟩ := ih
    cases tail with
    | nil => cases rest
    | cons => exact ⟨_, .next head args, by rw [discard v args]; exact last⟩

theorem sequence_iff :
    Red p (.eval ρ (.prim .sequence es) []) c ↔ Computes p ρ es c := by
  rw [primitive_iff]
  exact ⟨fun ⟨_, h, last⟩ => collect h last, run⟩

end ECMA.Sequences

/- §§12.9.6 and 13.2.8.6. An interpolation is evaluated and converted
   to a string before evaluating the next one. Rendered is kept typed
   throughout, so a partial template is never a numeric addition.
   The only assumed built-in is unmodified String.prototype.concat. -/
namespace ECMA.Templates
open Primitive TextMethods

structure Hole where
  expression : Expr
  suffix : JSText.Units

abbrev Rendered := Option (Except Error JSText.Units)

def wrap : Rendered → Eval.Answer
  | none => none
  | some (.error err) => some (.error err)
  | some (.ok s) => some (.ok (.str s))

-- This is the primitive ToString domain used by the native methods.
-- Every intermediate result must fit the ECMAScript string limit.
def substitute (base : JSText.Units) (v : Value) (suffix : JSText.Units) : Rendered :=
  match v with
  | .sym _ => some (.error .typeError)
  | _ => do
    let text ← Intrinsic.textUnits v
    let partialText := base ++ text
    if JSText.Valid partialText ∧ JSText.Valid (partialText ++ suffix) then
      some (.ok (partialText ++ suffix)) else none

def step (head : Rendered) (operand : Eval.Answer) (suffix : JSText.Units) : Rendered :=
  match head with
  | none => none
  | some (.error err) => some (.error err)
  | some (.ok s) =>
    match operand with
    | none => none
    | some (.error err) => some (.error err)
    | some (.ok v) => substitute s v suffix

def render (p : Program) (f : Eval.Handler) (ρ : Env) (head : Rendered) :
    List Hole → Rendered
  | [] => head
  | x :: xs => render p f ρ (step head (Eval.expr p f ρ x.expression) x.suffix) xs

def append (base : Expr) (hole : Hole) : Expr :=
  call .concat base [hole.expression, .lit (.str hole.suffix)]

def expression (base : Expr) : List Hole → Expr
  | [] => base
  | x :: xs => expression (append base x) xs

variable {p : Program} {f : Eval.Handler} {ρ : Env}

private theorem concatenate (s tail : JSText.Units) (converted : Option JSText.Units) :
    (converted.bind fun t =>
      if JSText.Valid (s ++ t) then
        if JSText.Valid (s ++ t ++ tail) then some (.ok (.str (s ++ t ++ tail)) : Completion)
        else none
      else none) =
    wrap (converted.bind fun t =>
      if JSText.Valid (s ++ t) ∧ JSText.Valid (s ++ t ++ tail)
      then some (.ok (s ++ t ++ tail)) else none) := by
  cases converted with
  | none => rfl
  | some t =>
    by_cases first : JSText.Valid (s ++ t) <;>
      by_cases last : JSText.Valid (s ++ t ++ tail) <;>
      simp only [Option.bind_some, first, last, and_true, and_false, ite_true, ite_false, wrap]

private theorem conversion (s : JSText.Units) (v : Value) (tail : JSText.Units) :
    native .concat [.str s, v, .str tail] = wrap (substitute s v tail) := by
  have step := concatenate s tail (Intrinsic.textUnits v)
  cases v <;> first | rfl | exact step

private theorem append_value {base : Expr} {head : Rendered}
    (h : Eval.expr p f ρ base = wrap head) (hole : Hole) :
    Eval.expr p f ρ (append base hole) =
      wrap (step head (Eval.expr p f ρ hole.expression) hole.suffix) := by
  rw [append, evaluation, h]
  cases head with
  | none => rfl
  | some answer =>
    cases answer with
    | error => rfl
    | ok s =>
      simp only [wrap, Eval.seq, Value.nullish, Bool.false_eq_true, ite_false, Eval.args,
        Eval.expr, step]
      cases Eval.expr p f ρ hole.expression with
      | none => rfl
      | some result =>
        cases result with
        | error => rfl
        | ok v => exact conversion s v hole.suffix

theorem render_eq {base : Expr} {head : Rendered}
    (h : Eval.expr p f ρ base = wrap head) (holes : List Hole) :
    Eval.expr p f ρ (expression base holes) = wrap (render p f ρ head holes) := by
  induction holes generalizing head base with
  | nil => exact h
  | cons hole holes ih => exact ih (append_value h hole)

theorem template_iff (p : Program) (ρ : Env) (start : JSText.Units)
    (holes : List Hole) (c : Completion) :
    Red p (.eval ρ (expression (.lit (.str start)) holes) []) c ↔
      ∃ fuel, wrap (render p (Eval.eval p fuel) ρ (some (.ok start)) holes) = some c := by
  rw [Eval.expr_iff]
  apply exists_congr
  intro fuel
  rw [render_eq (head := some (.ok start)) (by rfl)]

theorem error_stops (p : Program) (f : Eval.Handler) (ρ : Env)
    (err : Error) (holes : List Hole) :
    render p f ρ (some (.error err)) holes = some (.error err) := by
  induction holes with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem symbol_stops (p : Program) (f : Eval.Handler) (ρ : Env)
    (s : JSText.Units) (hole : Hole) (holes : List Hole) (id : Nat)
    (value : Eval.expr p f ρ hole.expression = some (.ok (.sym id))) :
    render p f ρ (some (.ok s)) (hole :: holes) = some (.error .typeError) := by
  rw [render, value]
  exact error_stops p f ρ .typeError holes

end ECMA.Templates
