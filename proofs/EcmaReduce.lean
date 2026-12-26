import EcmaEvaluate
import EcmaIntrinsicLaws

/- A symbolic proof should simplify a child before evaluating its parent.
   In particular, reducing BigInt(s.length) by definitional equality can
   attempt the entire binary64 conversion at a symbolic length. Keep each
   answer abstract until its constructor rule is applied. The only opaque
   term is a checked identity packaged with a proof of that identity. -/
namespace ECMA.Eval.Symbolic
open Primitive

private opaque keep (a : Answer) : {b : Answer // b = a} := ⟨a, rfl⟩

def term (p : Program) (h : Handler) (ρ : Env) (e : Expr) : Answer :=
  (keep (expr p h ρ e)).val

def arguments (p : Program) (h : Handler) (ρ : Env) (t : CallTarget)
    (vs : List Value) (es : List Expr) : Answer :=
  (keep (args p h ρ t vs es)).val

variable (p : Program) (h : Handler) (ρ : Env)

theorem term_eq (e : Expr) : term p h ρ e = expr p h ρ e := (keep _).property

theorem arguments_eq (t : CallTarget) (vs : List Value) (es : List Expr) :
    arguments p h ρ t vs es = args p h ρ t vs es := (keep _).property

theorem enter (n : Nat) (f : Proc) (vs : List Value) :
    eval p (n+1) f vs = term p (eval p n) (f.enter vs) f.body := by
  rw [term_eq, eval]

theorem lit (v : Value) : term p h ρ (.lit v) = some (.ok v) := by
  rw [term_eq, expr]

theorem get (x : Ident) : term p h ρ (.var x) =
    match ρ.locals.lookup x with
    | some v => some (.ok v)
    | none => some (.error .referenceError) := by
  cases found : ρ.locals.lookup x <;> rw [term_eq, expr, found]

theorem una (op : Unary) (x : Expr) :
    term p h ρ (.una op x) = seq (term p h ρ x) (unary op) := by
  simp only [term_eq, expr]

theorem bin (op : Source.Scalar.Binary) (x y : Expr) :
    term p h ρ (.bin op x y) = seq (term p h ρ x) (fun a => right op a (term p h ρ y)) := by
  simp only [term_eq, expr]

theorem cond (test x y : Expr) :
    term p h ρ (.cond test x y) =
      seq (term p h ρ test) (fun v => if truthy v then term p h ρ x else term p h ρ y) := by
  simp only [term_eq, expr]

theorem bind (name : Ident) (init body : Expr) :
    term p h ρ (.bind name init body) =
      seq (term p h ρ init) (fun v => term p h (ρ.push name v) body) := by
  simp only [term_eq, expr]

theorem prim (op : Intrinsic) (es : List Expr) :
    term p h ρ (.prim op es) = arguments p h ρ (.prim op) [] es := by
  rw [term_eq, arguments_eq, expr]

theorem call (name : Ident) (es : List Expr) :
    term p h ρ (.call name es) =
      match ρ.locals.lookup name with
      | some _ => arguments p h ρ (.direct none) [] es
      | none => match resolve p ρ.file ρ.imports name with
        | none => some (.error .referenceError)
        | some f => arguments p h ρ (.direct (some f)) [] es := by
  cases found : ρ.locals.lookup name <;> cases resolved : resolve p ρ.file ρ.imports name <;>
    simp only [term_eq, arguments_eq, expr, found, resolved]

theorem nil (t : CallTarget) (vs : List Value) :
    arguments p h ρ t vs [] =
      match t with
      | .direct (some f) => h f vs.reverse
      | .direct none => some (.error .typeError)
      | .prim op => native op vs.reverse := by
  rw [arguments_eq]
  cases t with
  | direct callee => cases callee <;> rw [args]
  | prim op => rw [args]

theorem cons (t : CallTarget) (vs : List Value) (x : Expr) (xs : List Expr) :
    arguments p h ρ t vs (x :: xs) =
      seq (term p h ρ x) (fun v => arguments p h ρ t (v :: vs) xs) := by
  simp only [arguments_eq, term_eq, args]

theorem length (s : JSText.Units) (valid : JSText.Valid s) :
    (JSNumber.fromBig s.length).isInteger = true ∧
    (JSNumber.fromBig s.length).asInt = (s.length : Int) := by
  have exactLength := JSText.length_exact s valid
  unfold JSNumber.toBig? at exactLength
  split at exactLength
  · exact ⟨by assumption, Option.some.inj exactLength⟩
  · contradiction

end ECMA.Eval.Symbolic
