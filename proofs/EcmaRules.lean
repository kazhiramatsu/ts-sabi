import EcmaSyntax

/- An operational semantics for strict direct calls. The control stack
   records precisely which expression is evaluated next and in which
   lexical environment. Returning from a function resumes the saved
   continuation. No supported context catches an abrupt completion.
   Rules follow ECMA-262 §§10.2, 13, 14 and the staging of evaluation in
   JSCert. There is no heap or mutable global environment in this fragment. -/
namespace ECMA
open Primitive
abbrev Completion := Except Error Value

structure Env where
  file : Ident
  imports : Imports
  locals : Locals

-- The expression after a successful initializer sees the new value.
-- A reassignment replaces the old binding without introducing another
-- cell for the same name. Saved continuations keep their old environment.
def Env.push (ρ : Env) (x : Ident) (v : Value) : Env :=
  { ρ with locals := (x, v) :: ρ.locals.filter (fun entry => entry.1 != x) }

theorem Env.pushed_lookup (ρ : Env) (x y : Ident) (v : Value) :
    (ρ.push x v).locals.lookup y = if y == x then some v else ρ.locals.lookup y := by
  simp only [push, List.lookup]
  by_cases same : y = x
  · simp [same]
  simp only [show (y == x) = false by simp [same], Bool.false_eq_true, ite_false]
  generalize ρ.locals = entries
  induction entries with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨key,old⟩ := entry
    by_cases eq : key = x
    · simp [eq, List.lookup, show (y == x) = false by simp [same], ih]
    simp [eq, List.lookup, ih]

theorem Env.pushed_names (ρ : Env) (x : Ident) (v : Value) :
    (ρ.push x v).locals.map Prod.fst =
      x :: (ρ.locals.map Prod.fst).filter (· != x) := by
  simp only [push, List.map_cons, List.filter_map, Function.comp_def]

theorem Env.pushed_unique {ρ : Env} (x : Ident) (v : Value)
    (h : (ρ.locals.map Prod.fst).Nodup) : ((ρ.push x v).locals.map Prod.fst).Nodup := by
  rw [pushed_names, List.nodup_cons]
  exact ⟨by simp, h.filter _⟩

-- Ordinary positional binding: extra values have already been evaluated.
-- A missing argument initializes its parameter to undefined.
def parameters : List Ident → List Value → Locals
  | [], _ => []
  | x :: xs, [] => (x, .undef) :: parameters xs []
  | x :: xs, v :: vs => (x, v) :: parameters xs vs

def Proc.enter (f : Proc) (vs : List Value) : Env :=
  ⟨f.file, f.imports, parameters f.params vs⟩

-- Once the callee is known, procedures and built-ins use the same
-- argument stack. Only the final dispatch distinguishes them.
inductive CallTarget where
  | direct (callee : Option Proc)
  | prim (op : Intrinsic)

inductive Frame where
  | unary (op : Unary)
  | left (ρ : Env) (op : Source.Scalar.Binary) (right : Expr)
  | right (op : Source.Scalar.Binary) (left : Value)
  | test (ρ : Env) (yes no : Expr)
  | bind (ρ : Env) (name : Ident) (body : Expr)
  | arg (ρ : Env) (target : CallTarget) (done : List Value) (rest : List Expr)

abbrev Stack := List Frame

inductive State where
  | eval (ρ : Env) (expr : Expr) (stack : Stack)
  | ret (v : Value) (stack : Stack)
  | args (ρ : Env) (target : CallTarget) (done : List Value) (rest : List Expr) (stack : Stack)
  | thrown (error : Error)

def resume (k : Stack) : Completion → State
  | .ok v => .ret v k
  | .error e => .thrown e

def start (f : Proc) (vs : List Value) : State := .eval (f.enter vs) f.body []

-- The small-step judgement is independent of the evaluator and its
-- step limit. Local values are primitives. If one hides a binding, the
-- arguments are still evaluated before the callability check fails.
inductive Step (p : Program) : State → State → Prop where
  | literal : Step p (.eval ρ (.lit v) k) (.ret v k)
  | variableValue (found : ρ.locals.lookup x = some v) :
      Step p (.eval ρ (.var x) k) (.ret v k)
  | unbound (missing : ρ.locals.lookup x = none) :
      Step p (.eval ρ (.var x) k) (.thrown .referenceError)
  | unary : Step p (.eval ρ (.una op e) k) (.eval ρ e (.unary op :: k))
  | applyUnary (result : ECMA.unary op v = some c) :
      Step p (.ret v (.unary op :: k)) (resume k c)
  | binary : Step p (.eval ρ (.bin op a b) k) (.eval ρ a (.left ρ op b :: k))
  | keep (skip : short op v = some true) :
      Step p (.ret v (.left ρ op b :: k)) (.ret v k)
  | takeRight (take : short op v = some false) :
      Step p (.ret v (.left ρ op b :: k)) (.eval ρ b k)
  | eager (strict : short op v = none) :
      Step p (.ret v (.left ρ op b :: k)) (.eval ρ b (.right op v :: k))
  | applyBinary (result : ECMA.binary op x y = some c) :
      Step p (.ret y (.right op x :: k)) (resume k c)
  | condition : Step p (.eval ρ (.cond e a b) k) (.eval ρ e (.test ρ a b :: k))
  | yes (pos : truthy v = true) :
      Step p (.ret v (.test ρ a b :: k)) (.eval ρ a k)
  | no (neg : truthy v = false) :
      Step p (.ret v (.test ρ a b :: k)) (.eval ρ b k)
  | init : Step p (.eval ρ (.bind x e b) k) (.eval ρ e (.bind ρ x b :: k))
  | extend : Step p (.ret v (.bind ρ x b :: k)) (.eval (ρ.push x v) b k)
  | shadow (found : ρ.locals.lookup name = some v) :
      Step p (.eval ρ (.call name es) k) (.args ρ (.direct none) [] es k)
  | callee (outside : ρ.locals.lookup name = none)
      (found : resolve p ρ.file ρ.imports name = some f) :
      Step p (.eval ρ (.call name es) k) (.args ρ (.direct (some f)) [] es k)
  | unresolved (outside : ρ.locals.lookup name = none)
      (missing : resolve p ρ.file ρ.imports name = none) :
      Step p (.eval ρ (.call name es) k) (.thrown .referenceError)
  | primitive : Step p (.eval ρ (.prim op es) k) (.args ρ (.prim op) [] es k)
  | nextArg :
      Step p (.args ρ f vs (e :: es) k) (.eval ρ e (.arg ρ f vs es :: k))
  | saveArg :
      Step p (.ret v (.arg ρ f vs es :: k)) (.args ρ f (v :: vs) es k)
  | notCallable : Step p (.args ρ (.direct none) vs [] k) (.thrown .typeError)
  | call : Step p (.args ρ (.direct (some f)) vs [] k) (.eval (f.enter vs.reverse) f.body k)
  | applyNative (result : native op vs.reverse = some c) :
      Step p (.args ρ (.prim op) vs [] k) (resume k c)

inductive Red (p : Program) : State → Completion → Prop where
  | done : Red p (.ret v []) (.ok v)
  | abrupt : Red p (.thrown e) (.error e)
  | step (head : Step p s t) (tail : Red p t c) : Red p s c

def Invokes (p : Program) (file name : Ident) (vs : List Value) (c : Completion) : Prop :=
  ∃ f, findProc p file name = some f ∧ Red p (start f vs) c

def Exports (p : Program) (file name : Ident) (vs : List Value) (c : Completion) : Prop :=
  ∃ f, findProc p file name = some f ∧ f.exported = true ∧ Red p (start f vs) c

end ECMA
