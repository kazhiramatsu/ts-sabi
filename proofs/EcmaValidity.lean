import EcmaTermination
import EcmaIntrinsicLaws
import EcmaRead

/- A valid program cannot manufacture a non-binary64 numeric rank or
   an out-of-domain string when its arguments are valid. We check literals
   independently of types. The transition invariant also covers local
   environments saved in suspended calls, branch arms and arguments. -/
namespace ECMA
open Primitive

mutual
  def literals : Expr → List Value
    | .lit v => [v]
    | .var _ => []
    | .una _ a => literals a
    | .bin _ a b | .bind _ a b => literals a ++ literals b
    | .cond c a b => literals c ++ literals a ++ literals b
    | .call _ es | .prim _ es => argumentLiterals es

  def argumentLiterals : List Expr → List Value
    | [] => []
    | e :: es => literals e ++ argumentLiterals es
end

def LiteralsValid (p : Program) : Prop := ∀ f ∈ p, ∀ v ∈ literals f.body, v.Valid

instance (p : Program) : Decidable (LiteralsValid p) := by
  unfold LiteralsValid
  infer_instance

namespace Validity

def values (vs : List Value) : Prop := ∀ v ∈ vs, v.Valid

def locals (vs : Locals) : Prop := ∀ pair ∈ vs, pair.2.Valid

def target : CallTarget → Prop
  | .direct none | .prim _ => True
  | .direct (some f) => values (literals f.body)

def frame : Frame → Prop
  | .unary _ => True
  | .left ρ _ b | .bind ρ _ b => locals ρ.locals ∧ values (literals b)
  | .right _ x => x.Valid
  | .test ρ a b => locals ρ.locals ∧ values (literals a) ∧ values (literals b)
  | .arg ρ f vs es =>
      locals ρ.locals ∧ target f ∧ values vs ∧ values (argumentLiterals es)

def stack (k : Stack) : Prop := ∀ h ∈ k, frame h

def state : State → Prop
  | .eval ρ e k => locals ρ.locals ∧ values (literals e) ∧ stack k
  | .ret v k => v.Valid ∧ stack k
  | .args ρ f vs es k =>
      locals ρ.locals ∧ target f ∧ values vs ∧ values (argumentLiterals es) ∧ stack k
  | .thrown _ => True

private theorem params {xs : List Ident} {vs : List Value} (h : values vs) :
    locals (parameters xs vs) := by
  induction xs generalizing vs with
  | nil => simp [locals, parameters]
  | cons x xs ih =>
    cases vs with
    | nil =>
      have tail := ih h
      simpa [locals, parameters] using tail
    | cons v vs =>
      have value : v.Valid := h v List.mem_cons_self
      have tail := ih (vs := vs) fun w hw => h w (List.mem_cons_of_mem v hw)
      exact List.forall_mem_cons.mpr ⟨value, tail⟩

private theorem lookup {xs : Locals} {name : Ident} {v : Value} (h : locals xs)
    (found : xs.lookup name = some v) : v.Valid := by
  obtain ⟨front, back, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  exact h (name, v) (List.mem_append_right _ List.mem_cons_self)

private theorem values_append (x y : List Value) :
    values (x ++ y) ↔ values x ∧ values y := by simp only [values, List.mem_append, or_imp, forall_and]

private theorem values_cons (v : Value) (vs : List Value) :
    values (v :: vs) ↔ v.Valid ∧ values vs := List.forall_mem_cons

private theorem values_nil : values [] := by simp [values]

private theorem stack_cons (x : Frame) (k : Stack) :
    stack (x :: k) ↔ frame x ∧ stack k := List.forall_mem_cons

private theorem locals_cons (x : Ident) (v : Value) (xs : Locals) :
    locals ((x, v) :: xs) ↔ v.Valid ∧ locals xs := List.forall_mem_cons

private theorem values_reverse (vs : List Value) : values vs.reverse ↔ values vs := by
  simp [values]

variable {p : Program} {s t : State} {v : Value}

theorem preserves (ok : LiteralsValid p) (step : Step p s t) (safe : state s) : state t := by
  cases step
  case extend =>
    have rest := (stack_cons ..).mp safe.2
    refine ⟨(locals_cons ..).mpr ⟨safe.1, ?_⟩, rest.1.2, rest.2⟩
    intro entry mem
    exact rest.1.1 _ (List.mem_filter.mp mem).1
  case variableValue found => exact ⟨lookup safe.1 found, safe.2.2⟩
  case applyUnary result =>
    cases ‹Completion›
    · trivial
    · exact ⟨unary_valid safe.1 result, (stack_cons ..).mp safe.2 |>.2⟩
  case applyBinary result =>
    cases ‹Completion›
    · trivial
    · have left := (stack_cons ..).mp safe.2
      exact ⟨binary_valid left.1 result, left.2⟩
  case applyNative result =>
    cases ‹Completion›
    · trivial
    · exact ⟨native_valid ((values_reverse _).mpr safe.2.2.1) result, safe.2.2.2.2⟩
  case callee found =>
    exact ⟨safe.1, ok _ (resolve_some found).1, values_nil, safe.2.1, safe.2.2⟩
  case call =>
    exact ⟨params ((values_reverse _).mpr safe.2.2.1), safe.2.1, safe.2.2.2.2⟩
  all_goals
    simp only [state, frame, stack_cons, literals, argumentLiterals,
      values_cons, values_append, values_nil, target, and_true, true_and] at safe ⊢ <;>
      grind

theorem initial (ok : LiteralsValid p) (hf : f ∈ p) (inputs : ∀ x ∈ vs, x.Valid) :
    state (start f vs) := ⟨params inputs, ok f hf, by simp [stack]⟩

private theorem reduction (ok : LiteralsValid p) (safe : state s) (h : Red p s c) :
    ∀ v : Value, c = .ok v → v.Valid := by
  induction h with
  | done => intro _ he; cases he; exact safe.1
  | abrupt => intro _ he; cases he
  | step head _ ih => exact ih (preserves ok head safe)

end Validity

variable {p : Program} {name file : Ident} {vs : List Value} {v : Value} {f g : Proc}

theorem Invokes.valid (call : Invokes p file name vs (.ok v))
    (ok : LiteralsValid p) (inputs : ∀ x ∈ vs, x.Valid) : v.Valid := by
  obtain ⟨_, found, h⟩ := call
  exact Validity.reduction ok (Validity.initial ok (List.mem_of_find?_eq_some found) inputs) h v rfl

theorem Exports.valid (call : Exports p file name vs (.ok v))
    (ok : LiteralsValid p) (inputs : ∀ x ∈ vs, x.Valid) : v.Valid := by
  obtain ⟨_, found, _, h⟩ := call
  exact Invokes.valid ⟨_, found, h⟩ ok inputs

-- A strict decrease along all static call edges also rules out recursive
-- dependencies hidden in unselected branches and unevaluated arguments.
namespace Cost

mutual
  private theorem expr_site (p : Program) (file : Ident) (imps : Imports) (e : Expr)
      (site : (name, arity) ∈ sites e) :
      target (cost p) (resolve p file imps name) < expr p (cost p) file imps e := by
    cases e with
    | lit | var => cases site
    | una _ x =>
      have := expr_site p file imps x site
      rw [expr]
      omega
    | bin _ a b | bind _ a b =>
      rw [sites] at site
      rw [expr]
      rcases List.mem_append.mp site with left | right
      · have := expr_site p file imps a left
        omega
      · have := expr_site p file imps b right
        omega
    | cond c a b =>
      rw [sites] at site
      rw [expr]
      rcases List.mem_append.mp site with left | right
      · rcases List.mem_append.mp left with test | yes
        · have := expr_site p file imps c test
          omega
        · have := expr_site p file imps a yes
          omega
      · have := expr_site p file imps b right
        omega
    | prim _ xs =>
      have := args_site p file imps xs site
      rw [expr]
      omega
    | call callee xs =>
      rw [sites] at site
      rw [expr]
      rcases List.mem_cons.mp site with key | arg
      · cases key
        omega
      · have := args_site p file imps xs arg
        omega

  private theorem args_site (p : Program) (file : Ident) (imps : Imports) (es : List Expr)
      (site : (name, arity) ∈ argumentSites es) :
      target (cost p) (resolve p file imps name) < arguments p (cost p) file imps es := by
    cases es with
    | nil => cases site
    | cons a rest =>
      rw [argumentSites] at site
      rw [arguments]
      rcases List.mem_append.mp site with left | right
      · have := expr_site p file imps a left
        omega
      · have := args_site p file imps rest right
        omega
end

end Cost

def StaticCall (p : Program) (f g : Proc) : Prop :=
  f ∈ p ∧ ∃ name arity, (name, arity) ∈ sites f.body ∧
    resolve p f.file f.imports name = some g

theorem Bounded.decreases (h : Bounded p) (call : StaticCall p f g) :
    cost p g < cost p f := by
  obtain ⟨hf, n, a, site, resolved⟩ := call
  have less := Cost.expr_site p f.file f.imports f.body site
  rw [resolved] at less
  exact Nat.lt_of_lt_of_le less (h f hf)

theorem Bounded.acyclic (h : Bounded p) (f : Proc) :
    ¬ Relation.TransGen (StaticCall p) f f := by
  have strict {a b} (path : Relation.TransGen (StaticCall p) a b) : cost p b < cost p a := by
    induction path with
    | single first => exact h.decreases first
    | tail _ last ih => exact Nat.lt_trans (h.decreases last) ih
  intro cycle
  exact (Nat.lt_irrefl _) (strict cycle)

namespace Cost
private def same (p : Program) (a b : Proc → Nat) (file : Ident) (imps : Imports)
    (ls : List (Ident × Nat)) : Prop :=
  ∀ x ∈ ls, target a (resolve p file imps x.1) = target b (resolve p file imps x.1)

private theorem same_append {p : Program} {a b : Proc → Nat} {file : Ident} {imps : Imports}
    {xs ys : List (Ident × Nat)} (h : same p a b file imps (xs ++ ys)) :
    same p a b file imps xs ∧ same p a b file imps ys :=
  ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩

mutual
  private theorem expr_congr {p : Program} {a b : Proc → Nat} {file : Ident} {imps : Imports}
      (e : Expr) (h : same p a b file imps (sites e)) :
      expr p a file imps e = expr p b file imps e := by
    cases e with
    | lit | var => rfl
    | una _ x => rw [expr, expr, expr_congr x h]
    | bin _ x y | bind _ x y =>
      have parts := same_append (xs := sites x) (ys := sites y) h
      rw [expr, expr, expr_congr x parts.1, expr_congr y parts.2]
    | cond c x y =>
      have parts := same_append (xs := sites c ++ sites x) (ys := sites y) h
      have start := same_append parts.1
      rw [expr, expr, expr_congr c start.1, expr_congr x start.2, expr_congr y parts.2]
    | prim _ es => rw [expr, expr, args_congr es h]
    | call n es =>
      have head := h (n, es.length) List.mem_cons_self
      have tail : same p a b file imps (argumentSites es) :=
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [expr, expr, args_congr es tail, head]

  private theorem args_congr {p : Program} {a b : Proc → Nat} {file : Ident} {imps : Imports}
      (es : List Expr) (h : same p a b file imps (argumentSites es)) :
      arguments p a file imps es = arguments p b file imps es := by
    cases es with
    | nil => rfl
    | cons x xs =>
      have parts := same_append (xs := sites x) (ys := argumentSites xs) h
      rw [arguments, arguments, expr_congr x parts.1, args_congr xs parts.2]
end

-- Length of an active path cannot exceed the number of procedures. A
-- repeated procedure would witness a directed cycle. Thus the estimate
-- stabilizes before reaching the bottom of any acyclic call graph.
private theorem stable {p : Program} (acyclic : ∀ f, ¬ Relation.TransGen (StaticCall p) f f)
    (fuel : Nat) {f : Proc} (hf : f ∈ p) (path : List Proc) (unique : path.Nodup)
    (inside : path ⊆ p) (reaches : ∀ x ∈ path, Relation.TransGen (StaticCall p) x f)
    (budget : p.length ≤ fuel + path.length) :
    estimate p (fuel + 1) f = estimate p fuel f := by
  induction fuel generalizing f path with
  | zero =>
    have distinct : (f :: path).Nodup :=
      List.nodup_cons.mpr ⟨fun mem => acyclic f (reaches f mem), unique⟩
    have bound := distinct.length_le_of_subset (List.cons_subset.mpr ⟨hf, inside⟩)
    rw [List.length_cons] at bound
    omega
  | succ fuel ih =>
    rw [estimate, estimate, body, body]
    apply expr_congr
    intro s site
    cases found : resolve p f.file f.imports s.1 with
    | none => rfl
    | some g =>
      have edge : StaticCall p f g := ⟨hf, s.1, s.2, site, found⟩
      have distinct : (f :: path).Nodup :=
        List.nodup_cons.mpr ⟨fun mem => acyclic f (reaches f mem), unique⟩
      apply ih (resolve_some found).1 (f :: path) distinct (List.cons_subset.mpr ⟨hf, inside⟩)
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | prior
        · exact .single edge
        · exact .tail (reaches _ prior) edge
      · rw [List.length_cons]
        omega

end Cost
theorem bounded_iff_acyclic (p : Program) :
    Bounded p ↔ ∀ f, ¬ Relation.TransGen (StaticCall p) f f := by
  refine ⟨Bounded.acyclic, ?_⟩
  intro h f hf
  exact Nat.le_of_eq (Cost.stable h p.length hf [] List.nodup_nil (List.nil_subset _)
    (by simp) (by simp))
end ECMA
