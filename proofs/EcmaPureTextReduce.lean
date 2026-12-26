import EcmaPureTextEval

/- Keep evaluation abstract between simplification steps. This prevents
   the kernel from normalizing the binary64 encoding of a symbolic
   UTF-16 length. Every constructor rule preserves the dispatch checks. -/
namespace ECMA.Purity.Text.Symbolic
open Primitive
open ECMA.Eval (Answer Handler seq right)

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
    (ρ.locals.lookup x).map Except.ok := by
  rw [term_eq, expr]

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
    term p h ρ (.prim op es) =
      if permitted op es then arguments p h ρ (.prim op) [] es else none := by
  simp only [term_eq, arguments_eq, expr]

theorem call (name : Ident) (es : List Expr) :
    term p h ρ (.call name es) = (do
      _root_.guard (ρ.locals.lookup name).isNone
      let f ← resolve p ρ.file ρ.imports name
      arguments p h ρ (.direct (some f)) [] es) := by
  simp only [term_eq, arguments_eq, expr]

theorem nil (t : CallTarget) (vs : List Value) :
    arguments p h ρ t vs [] =
      if dispatch t vs [] then
        match t with
        | .direct (some f) => h f vs.reverse
        | .direct none => none
        | .prim op => native op vs.reverse
      else none := by
  rw [arguments_eq]
  cases t with
  | direct callee => cases callee <;> rw [args]
  | prim op => rw [args]

theorem cons (t : CallTarget) (vs : List Value) (x : Expr) (xs : List Expr) :
    arguments p h ρ t vs (x :: xs) =
      if dispatch t vs (x :: xs) then
        seq (term p h ρ x) (fun v => arguments p h ρ t (v :: vs) xs)
      else none := by
  simp only [arguments_eq, term_eq, args]

end ECMA.Purity.Text.Symbolic
