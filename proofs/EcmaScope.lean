import EcmaRead
import EcmaInterpreter
import EcmaIntrinsicLaws

/- The interpreter also operates on arbitrary manually constructed
   programs. Check the lexical scopes of a decoded program once, then prove
   that every dynamic lookup on every path succeeds, including in nested
   calls. No fuel, result type or termination hypothesis is needed. -/
namespace ECMA
open Primitive

namespace Scope

mutual
  def check (names : List Ident) : Expr → Bool
    | .lit _ => true
    | .var n => names.contains n
    | .una _ e => check names e
    | .bin _ a b => check names a && check names b
    | .cond c a b => check names c && check names a && check names b
    | .bind n init rest =>
      check names init && check (n :: names.filter (· != n)) rest
    | .call n args => !names.contains n && checkArgs names args
    | .prim _ args => checkArgs names args

  def checkArgs (names : List Ident) : List Expr → Bool
    | [] => true
    | x :: xs => check names x && checkArgs names xs
end

end Scope

def Scoped (p : Program) : Prop :=
  ∀ f ∈ p, f.params.Nodup ∧ Scope.check f.params f.body = true

instance (p : Program) : Decidable (Scoped p) := by unfold Scoped; infer_instance

namespace Scope

-- Environments in saved continuations must stay valid. Each clause for
-- a suspended argument list also counts the already evaluated arguments.
def Ready (p : Program) (ρ : Env) (e : Expr) : Prop :=
  (ρ.locals.map Prod.fst).Nodup ∧ check (ρ.locals.map Prod.fst) e = true ∧
    ∀ s ∈ sites e, (resolve p ρ.file ρ.imports s.1).map (·.params.length) = some s.2

def ReadyArgs (p : Program) (ρ : Env) (xs : List Expr) : Prop :=
  (ρ.locals.map Prod.fst).Nodup ∧ checkArgs (ρ.locals.map Prod.fst) xs = true ∧
    ∀ s ∈ argumentSites xs, (resolve p ρ.file ρ.imports s.1).map (·.params.length) = some s.2

def Target (p : Program) (callee : Option Proc) (arity : Nat) : Prop :=
  ∃ g ∈ p, callee = some g ∧ g.params.length = arity

-- Built-ins do not enter a user procedure. Their argument lists need
-- lexical checks, while arity checks apply only to ordinary calls.
def Dispatch (p : Program) (target : CallTarget) (arity : Nat) : Prop :=
  match target with
  | .direct f => Target p f arity
  | .prim _ => True

def Saved (p : Program) : Frame → Prop
  | .unary _ | .right _ _ => True
  | .left ρ _ e => Ready p ρ e
  | .test ρ a b => Ready p ρ a ∧ Ready p ρ b
  | .bind ρ x b => ∀ v, Ready p (ρ.push x v) b
  | .arg ρ f vs es => Dispatch p f (vs.length + 1 + es.length) ∧ ReadyArgs p ρ es

def StackOK (p : Program) : Stack → Prop
  | [] => True
  | h :: t => Saved p h ∧ StackOK p t

def Safe (p : Program) : State → Prop
  | .eval ρ e k => Ready p ρ e ∧ StackOK p k
  | .ret _ k => StackOK p k
  | .args ρ f vs es k =>
    Dispatch p f (vs.length + es.length) ∧ ReadyArgs p ρ es ∧ StackOK p k
  | .thrown e => e ≠ .referenceError

variable {p : Program} {ρ : Env} {x : Ident} {f : Proc}
    {s t : State} {k : Stack} {es : List Expr} {e a b : Expr}

theorem parameter_names (names : List Ident) (vs : List Value) :
    (parameters names vs).map Prod.fst = names := by
  induction names generalizing vs with
  | nil => rfl
  | cons _ _ ih => cases vs <;> simp [parameters, ih]

private theorem lookup_iff : ρ.locals.lookup x = none ↔ x ∉ ρ.locals.map Prod.fst := by
  rw [List.lookup_eq_none_iff]
  constructor
  · intro outside member
    obtain ⟨a, mem, eq⟩ := List.mem_map.mp member
    simpa [eq] using outside a mem
  · intro absent a member
    have ne : x ≠ a.1 := fun eq => absent (List.mem_map.mpr ⟨_, member, eq.symm⟩)
    simpa using ne

private theorem missing_iff {n : Ident} {l : List Ident} :
    l.contains n = false ↔ n ∉ l := by simp

theorem Ready.variable (r : Ready p ρ (.var x)) : ∃ v, ρ.locals.lookup x = some v := by
  have mem : x ∈ ρ.locals.map Prod.fst := by simpa [check] using r.2.1
  cases key : ρ.locals.lookup x with
  | none => exact (lookup_iff.mp key mem).elim
  | some v => exact ⟨v, rfl⟩

theorem Ready.callee (r : Ready p ρ (.call x es)) :
    ρ.locals.lookup x = none ∧ Target p (resolve p ρ.file ρ.imports x) es.length ∧
      ReadyArgs p ρ es := by
  obtain ⟨distinct, valid, targets⟩ := r
  simp only [sites, List.forall_mem_cons] at targets
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', missing_iff] at valid
  obtain ⟨g, found, length⟩ := Option.map_eq_some_iff.mp targets.1
  exact ⟨lookup_iff.mpr valid.1, ⟨_, (resolve_some found).1, found, length⟩,
    ⟨distinct, valid.2, targets.2⟩⟩

private theorem entered (closed : Closed p) (scope : Scoped p) (hf : f ∈ p) (vs : List Value) :
    Ready p (f.enter vs) f.body := by
  simp only [Ready, Proc.enter, parameter_names]
  exact ⟨(scope f hf).1, (scope f hf).2, closed.2 f hf⟩

private theorem Ready.binary {op : Source.Scalar.Binary} (r : Ready p ρ (.bin op a b)) :
    Ready p ρ a ∧ Ready p ρ b := by
  simp only [Ready, check, Bool.and_eq_true, sites, List.forall_mem_append] at *
  exact ⟨⟨r.1, r.2.1.1, r.2.2.1⟩, ⟨r.1, r.2.1.2, r.2.2.2⟩⟩

private theorem Ready.condition (r : Ready p ρ (.cond e a b)) :
    Ready p ρ e ∧ Ready p ρ a ∧ Ready p ρ b := by
  simp only [Ready, check, Bool.and_eq_true, sites, List.forall_mem_append] at *
  exact ⟨⟨r.1, r.2.1.1.1, r.2.2.1.1⟩, ⟨r.1, r.2.1.1.2, r.2.2.1.2⟩,
    ⟨r.1, r.2.1.2, r.2.2.2⟩⟩

private theorem Ready.bind (r : Ready p ρ (.bind x a b)) :
    Ready p ρ a ∧ ∀ v, Ready p (ρ.push x v) b := by
  simp only [Ready, check, Bool.and_eq_true, sites, List.forall_mem_append] at r
  refine ⟨⟨r.1, r.2.1.1, r.2.2.1⟩, fun v => ⟨Env.pushed_unique x v r.1, ?_, r.2.2.2⟩⟩
  rw [Env.pushed_names]
  exact r.2.1.2

private theorem ReadyArgs.parts (r : ReadyArgs p ρ (e :: es)) :
    Ready p ρ e ∧ ReadyArgs p ρ es := by
  simp only [Ready, ReadyArgs, checkArgs, Bool.and_eq_true, argumentSites, List.forall_mem_append] at *
  exact ⟨⟨r.1, r.2.1.1, r.2.2.1⟩, ⟨r.1, r.2.1.2, r.2.2.2⟩⟩

theorem initial (closed : Closed p) (scope : Scoped p) (hf : f ∈ p) (vs : List Value) :
    Safe p (start f vs) := ⟨entered closed scope hf vs, trivial⟩

theorem preserve (closed : Closed p) (scope : Scoped p) (safe : Safe p s) (step : Step p s t) :
    Safe p t := by
  cases step with
  | literal | variableValue => exact safe.2
  | unbound missing =>
    obtain ⟨_, key⟩ := safe.1.variable
    simp [missing] at key
  | unary => exact ⟨safe.1, trivial, safe.2⟩
  | applyUnary result =>
    rename_i _ _ completion _
    cases completion with
    | ok => exact safe.2
    | error x =>
      have key := ((unary_throw_iff _ _ _).mp result).2.2
      rw [key]
      simp [Safe, resume]
  | binary =>
    obtain ⟨a, b⟩ := safe.1.binary
    exact ⟨a, b, safe.2⟩
  | keep => exact safe.2
  | takeRight => exact ⟨safe.1, safe.2⟩
  | eager => exact ⟨safe.1, trivial, safe.2⟩
  | applyBinary result =>
    rename_i _ _ _ completion _
    cases completion with
    | ok => exact safe.2
    | error x =>
      rcases binary_throw result with rfl | ⟨rfl, _⟩ <;> simp [Safe, resume]
  | condition =>
    obtain ⟨c, branches⟩ := safe.1.condition
    exact ⟨c, branches, safe.2⟩
  | yes => exact ⟨safe.1.1, safe.2⟩
  | no => exact ⟨safe.1.2, safe.2⟩
  | init =>
    obtain ⟨init, body⟩ := safe.1.bind
    exact ⟨init, body, safe.2⟩
  | extend => exact ⟨safe.1 _, safe.2⟩
  | shadow found =>
    have key := safe.1.callee.1
    rw [found] at key
    cases key
  | callee _ found =>
    obtain ⟨_, target, args⟩ := safe.1.callee
    rw [found] at target
    exact ⟨by simpa [Dispatch] using target, args, safe.2⟩
  | unresolved _ missing =>
    obtain ⟨_, _, key, _⟩ := safe.1.callee.2.1
    rw [missing] at key
    cases key
  | primitive => exact ⟨trivial, safe.1, safe.2⟩
  | applyNative result =>
    cases ‹Completion› with
    | ok => exact safe.2.2
    | error e =>
      intro eq
      subst e
      exact native_no_reference _ _ result
  | nextArg =>
    obtain ⟨first, rest⟩ := safe.2.1.parts
    exact ⟨first, ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using safe.1, rest⟩, safe.2.2⟩
  | saveArg => exact ⟨safe.1.1, safe.1.2, safe.2⟩
  | notCallable =>
    obtain ⟨_, _, impossible, _⟩ := safe.1
    cases impossible
  | call =>
    obtain ⟨_, mem, eq, _⟩ := safe.1
    cases eq
    exact ⟨entered closed scope mem _, safe.2.2⟩

-- This includes the initial state, so the very first expression of a
-- procedure is checked too. No assumption about returning is needed.
def Visited (p : Program) (f : Proc) (vs : List Value) (s : State) : Prop :=
  s = start f vs ∨ Relation.TransGen (Step p) (start f vs) s

variable {vs : List Value} {file name : Ident} {c : Completion}

theorem Visited.safe (path : Visited p f vs s) (closed : Closed p) (scope : Scoped p)
    (hf : f ∈ p) : Safe p s := by
  have first := initial closed scope hf vs
  rcases path with rfl | later
  · exact first
  induction later with
  | single step => exact preserve closed scope first step
  | tail _ step ih => exact preserve closed scope ih step

private theorem at_key {xs : Locals} {v : Value}
    (distinct : (xs.map Prod.fst).Nodup) (member : (x, v) ∈ xs) : xs.lookup x = some v := by
  induction xs with
  | nil => cases member
  | cons a xs ih =>
    obtain ⟨n, y⟩ := a
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with eq | mem
    · cases eq
      exact List.lookup_cons_self
    · have ne : x ≠ n := by
        intro eq
        exact distinct.1 (List.mem_map.mpr ⟨_, mem, eq⟩)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, ih distinct.2 mem]

theorem Visited.variable (path : Visited p f vs (.eval ρ (.var x) k)) (closed : Closed p)
    (scope : Scoped p) (hf : f ∈ p) :
    ∃ v, ρ.locals.lookup x = some v ∧ (∀ w, (x, w) ∈ ρ.locals ↔ w = v) ∧
      Step p (.eval ρ (.var x) k) (.ret v k) := by
  have ready := (path.safe closed scope hf).1
  obtain ⟨v, key⟩ := ready.variable
  refine ⟨v, key, ?_, .variableValue key⟩
  intro w
  constructor
  · intro mem
    exact Option.some.inj ((at_key ready.1 mem).symm.trans key)
  · rintro rfl
    obtain ⟨_, _, same, _⟩ := List.lookup_eq_some_iff.mp key
    rw [same]
    simp

theorem Visited.callee (path : Visited p f vs (.eval ρ (.call x es) k)) (closed : Closed p)
    (scope : Scoped p) (hf : f ∈ p) :
    ρ.locals.lookup x = none ∧ ∃ g ∈ p, resolve p ρ.file ρ.imports x = some g ∧
      g.params.length = es.length ∧ g.name = x ∧
      (g.file = ρ.file ∨ ρ.imports.lookup x = some g.file ∧ g.exported = true) ∧
      Step p (.eval ρ (.call x es) k) (.args ρ (.direct (some g)) [] es k) := by
  obtain ⟨outside, ⟨g, mem, found, arity⟩, _⟩ := (path.safe closed scope hf).1.callee
  obtain ⟨_, named, visible⟩ := resolve_some found
  exact ⟨outside, _, mem, found, arity, named, visible, .callee outside found⟩

theorem Visited.dispatch {target : Option Proc} {args : List Value}
    (path : Visited p f vs (.args ρ (.direct target) args [] k)) (closed : Closed p)
    (scope : Scoped p) (hf : f ∈ p) :
    ∃ g ∈ p, target = some g ∧ g.params.length = args.length ∧
      Step p (.args ρ (.direct target) args [] k) (.eval (g.enter args.reverse) g.body k) := by
  obtain ⟨g, mem, rfl, arity⟩ := (path.safe closed scope hf).1
  exact ⟨_, mem, rfl, arity, .call⟩

theorem safe_result (closed : Closed p) (scope : Scoped p) (safe : Safe p s)
    (run : Red p s c) : c ≠ .error .referenceError := by
  induction run with
  | done => intro eq; cases eq
  | abrupt => exact fun eq => safe (Except.error.inj eq)
  | step head _ ih => exact ih (preserve closed scope safe head)

end Scope

theorem Scoped.no_reference_error {p : Program} (scope : Scoped p) (closed : Closed p)
    (file name : Ident) (vs : List Value) :
    ¬ Invokes p file name vs (.error .referenceError) := by
  rintro ⟨_, hit, run⟩
  exact Scope.safe_result closed scope (Scope.initial closed scope (findProc_some hit).1 _) run rfl

theorem Scoped.interpreter_safe {p : Program} (scope : Scoped p) (closed : Closed p)
    (fuel : Nat) (file name : Ident) (vs : List Value) :
    invoke p fuel file name vs ≠ .done (.error .referenceError) :=
  fun hit => scope.no_reference_error closed file name vs (invoke_sound hit)

end ECMA
