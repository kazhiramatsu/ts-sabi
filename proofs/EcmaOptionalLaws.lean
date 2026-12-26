import EcmaOptional
import EcmaStringLaws

/- ChainEvaluation (§13.3.9.2). A short circuit stops evaluation of
   every remaining link, including keys and argument lists. A nullish
   intermediate result of a *successful* access is ordinary data until
   another optional link tests it. -/
namespace ECMA.Optional
open Primitive

variable {p : Program} {ρ : Env} {f : Eval.Handler}
  {base : Expr} {slot : Ident} {v : Value} {rest : List Link}
  {op : Intrinsic} {args : List Expr} {c : Completion}

def stringReceiver : Value → Bool
  | .str _ => true
  | _ => false

def follow (p : Program) (f : Eval.Handler) (ρ : Env) (a : Eval.Answer) :
    List Link → Eval.Answer
  | [] => a
  | .short _ :: tail => Eval.seq a fun x =>
    if x.nullish then some (.ok .undef) else follow p f ρ (some (.ok x)) tail
  | .length :: tail =>
    follow p f ρ (Eval.seq a fun x => native .length [x]) tail
  | .index key :: tail =>
    follow p f ρ (Eval.seq a fun x => Eval.seq (Eval.expr p f ρ key) fun k =>
      native .textIndex [x,k]) tail
  | .method method es :: tail =>
    follow p f ρ (Eval.seq a fun x =>
      if x.nullish then some (.error .typeError) else Eval.args p f ρ (.prim method) [x] es) tail
  | .optionalCall _ method es :: tail => Eval.seq a fun x =>
    if x.nullish then some (.error .typeError)
    else if stringReceiver x then
      follow p f ρ (Eval.args p f ρ (.prim method) [x] es) tail
    else some (.ok .undef)

private theorem temp (p : Program) (f : Eval.Handler) (ρ : Env) (slot : Ident) (v : Value) :
    Eval.expr p f (ρ.push slot v) (.var slot) = some (.ok v) := by
  simp [Eval.expr, Env.push]

theorem optional_base (p : Program) (f : Eval.Handler) (ρ : Env)
    (base : Expr) (slot : Ident) (tail : List Link) :
    Eval.expr p f ρ (lower base (.short slot :: tail)) =
      Eval.seq (Eval.expr p f ρ base) fun x =>
        if x.nullish then some (.ok .undef)
        else Eval.expr p f (ρ.push slot x) (lower (.var slot) tail) := by
  rw [lower, Eval.expr]
  apply congrArg (Eval.seq _)
  funext x
  rw [Eval.expr, Eval.expr, Eval.expr, temp]
  cases x <;> rfl

theorem optional_call (p : Program) (f : Eval.Handler) (ρ : Env)
    (base : Expr) (slot : Ident) (method : Intrinsic) (es : List Expr) (tail : List Link) :
    Eval.expr p f ρ (lower base (.optionalCall slot method es :: tail)) =
      Eval.seq (Eval.expr p f ρ base) fun x =>
        if x.nullish then some (.error .typeError)
        else if stringReceiver x then
          Eval.expr p f (ρ.push slot x) (lower (.prim method (.var slot :: es)) tail)
        else some (.ok .undef) := by
  rw [lower, Eval.expr, Eval.expr, Eval.args]
  cases Eval.expr p f ρ base with
  | none => rfl
  | some ans =>
    cases ans with
    | error => rfl
    | ok x =>
      cases x <;> simp only [Eval.seq, Eval.args, List.reverse_cons, List.reverse_nil,
        List.nil_append, native, Intrinsic.checkReceiver, Value.nullish, stringReceiver,
        Bool.false_eq_true, ite_false, ite_true]
      all_goals try rfl
      all_goals rw [Eval.expr, Eval.expr, Eval.expr, Eval.expr, Eval.expr, temp]; rfl

-- Even an unbounded or unsupported suffix cannot affect a nullish base.
theorem skips_tail (start : Red p (.eval ρ base []) (.ok v)) (nullish : v.nullish = true)
    (slot : Ident) (tail : List Link) :
    Red p (.eval ρ (lower base (.short slot :: tail)) []) (.ok .undef) := by
  obtain ⟨n, h⟩ := Eval.expr_iff.mp start
  exact Eval.expr_iff.mpr ⟨n, by rw [optional_base, h, Eval.seq, ite_eq_left nullish]⟩

theorem receiver_error (start : Red p (.eval ρ base []) (.ok v)) (nullish : v.nullish = true)
    (slot : Ident) (method : Intrinsic) (es : List Expr) (tail : List Link) :
    Red p (.eval ρ (lower base (.optionalCall slot method es :: tail)) []) (.error .typeError) := by
  obtain ⟨n, h⟩ := Eval.expr_iff.mp start
  exact Eval.expr_iff.mpr ⟨n, by rw [optional_call, h, Eval.seq, ite_eq_left nullish]⟩

theorem skips_arguments (start : Red p (.eval ρ base []) (.ok v)) (live : v.nullish = false)
    (missing : stringReceiver v = false)
    (slot : Ident) (method : Intrinsic) (es : List Expr) (tail : List Link) :
    Red p (.eval ρ (lower base (.optionalCall slot method es :: tail)) []) (.ok .undef) := by
  obtain ⟨n, h⟩ := Eval.expr_iff.mp start
  refine Eval.expr_iff.mpr ⟨n, ?_⟩
  rw [optional_call, h, Eval.seq]
  simp only [live, missing, Bool.false_eq_true, ite_false]

private def Same (slot : Ident) (ρ γ : Env) : Prop :=
  ρ.file = γ.file ∧ ρ.imports = γ.imports ∧
    ∀ x, x ≠ slot → ρ.locals.lookup x = γ.locals.lookup x

private theorem pushed (ρ : Env) (slot : Ident) (v : Value) : Same slot (ρ.push slot v) ρ := by
  refine ⟨rfl, rfl, ?_⟩
  intro x ne
  simp [Env.pushed_lookup, ne]

variable {γ : Env}

private theorem Same.push (h : Same slot ρ γ) (name : Ident) (v : Value) :
    Same slot (ρ.push name v) (γ.push name v) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro x ne
  simp [Env.pushed_lookup, h.2.2 x ne]

mutual
  private theorem same_expr {ρ γ : Env} (p : Program) (f : Eval.Handler) (h : Same slot ρ γ)
      (e : Expr) (fresh : avoids slot e = true) :
      Eval.expr p f ρ e = Eval.expr p f γ e := by
    cases e with
    | lit => rfl
    | var x =>
      simp only [avoids, bne_iff_ne] at fresh
      rw [Eval.expr, Eval.expr, h.2.2 x fresh]
    | una op x => rw [Eval.expr, Eval.expr, same_expr p f h x fresh]
    | bin op x y =>
      obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp fresh
      simp only [Eval.expr, same_expr p f h x l, same_expr p f h y r]
    | cond t yes no =>
      simp only [avoids, Bool.and_eq_true] at fresh
      simp only [Eval.expr, same_expr p f h t fresh.1.1, same_expr p f h yes fresh.1.2,
        same_expr p f h no fresh.2]
    | bind x init body =>
      obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp fresh
      simp only [Eval.expr, same_expr p f h init first]
      apply congrArg (Eval.seq _)
      funext v
      exact same_expr p f (h.push x v) body second
    | prim op es => exact same_args p f h (.prim op) [] es fresh
    | call x es =>
      simp only [avoids, Bool.and_eq_true, bne_iff_ne] at fresh
      rw [Eval.expr, Eval.expr, h.2.2 x fresh.1, h.1, h.2.1]
      cases γ.locals.lookup x with
      | some => exact same_args p f h _ _ es fresh.2
      | none =>
        cases resolve p γ.file γ.imports x with
        | none => rfl
        | some => exact same_args p f h _ _ es fresh.2

  private theorem same_args {ρ γ : Env} (p : Program) (f : Eval.Handler) (h : Same slot ρ γ)
      (target : CallTarget) (vs : List Value) (es : List Expr)
      (fresh : argumentsAvoid slot es = true) :
      Eval.args p f ρ target vs es = Eval.args p f γ target vs es := by
    cases es with
    | nil => rfl
    | cons e es =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp fresh
      rw [Eval.args, Eval.args, same_expr p f h e head]
      apply congrArg (Eval.seq _)
      funext v
      exact same_args p f h target (v :: vs) es tail
end

private theorem same_follow (p : Program) (f : Eval.Handler) (h : Same slot ρ γ)
    (a : Eval.Answer) (links : List Link) (fresh : unrelated slot links = true) :
    follow p f ρ a links = follow p f γ a links := by
  induction links generalizing a with
  | nil => rfl
  | cons link tail ih =>
    cases link with
    | short =>
      simp only [follow]
      apply congrArg (Eval.seq _)
      funext v
      rw [ih _ fresh]
    | length => exact ih _ fresh
    | index key =>
      obtain ⟨keyOk, restOk⟩ := Bool.and_eq_true_iff.mp fresh
      simp only [follow, same_expr p f h key keyOk]
      exact ih _ restOk
    | method op es =>
      obtain ⟨argsOk, restOk⟩ := Bool.and_eq_true_iff.mp fresh
      simp only [follow, fun vs => same_args p f h (.prim op) vs es argsOk]
      exact ih _ restOk
    | optionalCall name op es =>
      obtain ⟨argsOk, restOk⟩ := Bool.and_eq_true_iff.mp fresh
      simp only [follow, fun vs => same_args p f h (.prim op) vs es argsOk, fun a => ih a restOk]

theorem lower_eq (p : Program) (f : Eval.Handler) (ρ : Env) (base : Expr)
    (links : List Link) (safe : hygienic links = true) :
    Eval.expr p f ρ (lower base links) = follow p f ρ (Eval.expr p f ρ base) links := by
  induction links generalizing ρ base with
  | nil => rfl
  | cons link tail ih =>
    cases link with
    | short name =>
      obtain ⟨fresh, ok⟩ := Bool.and_eq_true_iff.mp safe
      rw [optional_base, follow]
      apply congrArg (Eval.seq _)
      funext v
      rw [ih _ _ ok, temp, same_follow p f (pushed ρ name v) _ tail fresh]
    | length =>
      rw [lower, ih _ _ safe, follow]
      rfl
    | index key =>
      rw [lower, ih _ _ safe, follow]
      rfl
    | method op es =>
      rw [lower, ih _ _ safe, follow]
      rw [← TextMethods.evaluation p f ρ op base es]
      rfl
    | optionalCall name op es =>
      simp only [hygienic, Bool.and_eq_true] at safe
      rw [optional_call, follow]
      apply congrArg (Eval.seq _)
      funext v
      rw [ih _ _ safe.2, Eval.expr, Eval.args, temp, Eval.seq]
      rw [same_args p f (pushed ρ name v) _ _ es safe.1.1,
        same_follow p f (pushed ρ name v) _ tail safe.1.2]

theorem chain_iff (p : Program) (ρ : Env) (base : Expr)
    (links : List Link) (safe : hygienic links = true) (c : Completion) :
    Red p (.eval ρ (lower base links) []) c ↔
      ∃ fuel, follow p (Eval.eval p fuel) ρ (Eval.expr p (Eval.eval p fuel) ρ base) links =
        some c := by
  rw [Eval.expr_iff]
  apply exists_congr
  intro n
  rw [lower_eq _ _ _ _ _ safe]

theorem compiled_iff {base e : Expr} {links : List Link} (code : compile base links = some e)
    (p : Program) (ρ : Env) (c : Completion) :
    Red p (.eval ρ e []) c ↔
      ∃ fuel, follow p (Eval.eval p fuel) ρ (Eval.expr p (Eval.eval p fuel) ρ base) links =
        some c := by
  obtain ⟨safe, rfl⟩ := compile_iff.mp code
  exact chain_iff _ _ _ _ safe _

end ECMA.Optional
