import EcmaScope
import EcmaTermination

/- Isolation for primitive, strict modules. Beyond lexical scope we
   check the operators on *all* paths, including private procedures and
   the argument lists in saved continuations. "sequence" is the internal
   operator for comma expressions and void. Other Intrinsics may require
   a mutable global, a property read or a prototype method.

   The open machine below permits arbitrary host behaviour at a lookup
   outside the module, property operation or ambient call. It records
   even accesses which leave the host unchanged. -/
namespace ECMA.Purity
open Primitive

def localOp : Intrinsic → Bool
  | .sequence => true
  | _ => false

mutual
  def check : Expr → Bool
    | .lit _ | .var _ => true
    | .una _ a => check a
    | .bin _ a b | .bind _ a b => check a && check b
    | .cond c a b => check c && check a && check b
    | .call _ args => arguments args
    | .prim op args => localOp op && arguments args

  def arguments : List Expr → Bool
    | [] => true
    | a :: as => check a && arguments as
end

def Isolated (p : Program) : Prop := ∀ f ∈ p, check f.body = true

instance (p : Program) : Decidable (Isolated p) := by unfold Isolated; infer_instance

def Internal : CallTarget → Prop
  | .direct _ => True
  | .prim op => localOp op = true

def CleanFrame : Frame → Prop
  | .unary _ | .right _ _ => True
  | .left _ _ e | .bind _ _ e => check e = true
  | .test _ a b => check a = true ∧ check b = true
  | .arg _ f _ es => Internal f ∧ arguments es = true

def CleanStack : Stack → Prop
  | [] => True
  | frame :: rest => CleanFrame frame ∧ CleanStack rest

def Clean : State → Prop
  | .eval _ e k => check e = true ∧ CleanStack k
  | .ret _ k => CleanStack k
  | .args _ target _ es k => Internal target ∧ arguments es = true ∧ CleanStack k
  | .thrown _ => True

variable {p : Program} {f : Proc} {s t : State} {vs : List Value}

theorem preserve (iso : Isolated p) (safe : Scope.Safe p s)
    (clean : Clean s) (step : Step p s t) : Clean t := by
  cases step with
  | literal | variableValue => exact clean.2
  | unbound | unresolved | notCallable => trivial
  | unary => exact ⟨clean.1, trivial, clean.2⟩
  | applyUnary | applyBinary =>
    cases ‹Completion› with
    | ok => exact clean.2
    | error => trivial
  | binary | init =>
    have h := clean.1
    simp only [check, Bool.and_eq_true] at h
    exact ⟨h.1, h.2, clean.2⟩
  | keep => exact clean.2
  | takeRight | extend => exact ⟨clean.1, clean.2⟩
  | eager => exact ⟨clean.1, trivial, clean.2⟩
  | condition =>
    have h := clean.1
    simp only [check, Bool.and_eq_true] at h
    exact ⟨h.1.1, ⟨h.1.2, h.2⟩, clean.2⟩
  | yes => exact ⟨clean.1.1, clean.2⟩
  | no => exact ⟨clean.1.2, clean.2⟩
  | shadow | callee => exact ⟨trivial, clean.1, clean.2⟩
  | primitive =>
    have h := clean.1
    simp only [check, Bool.and_eq_true] at h
    exact ⟨h.1, h.2, clean.2⟩
  | nextArg =>
    have h := clean.2.1
    simp only [arguments, Bool.and_eq_true] at h
    exact ⟨h.1, ⟨clean.1, h.2⟩, clean.2.2⟩
  | saveArg => exact ⟨clean.1.1, clean.1.2, clean.2⟩
  | call =>
    obtain ⟨_, mem, eq, _⟩ := safe.1
    cases eq
    exact ⟨iso _ mem, clean.2.2⟩
  | applyNative =>
    cases ‹Completion› with
    | ok => exact clean.2.2
    | error => trivial

-- Intercept an ambient name or a potentially effectful operation
-- before its arguments are run. A suspended dispatch is checked too.
def external (p : Program) : State → Bool
  | .eval ρ (.var x) _ => (ρ.locals.lookup x).isNone
  | .eval ρ (.call x _) _ =>
    (ρ.locals.lookup x).isSome || (resolve p ρ.file ρ.imports x).isNone
  | .eval _ (.prim op _) _ | .args _ (.prim op) _ _ _ => !localOp op
  | .args _ (.direct none) _ _ _ => true
  | _ => false

theorem internal (safe : Scope.Safe p s) (clean : Clean s) : external p s = false := by
  cases s with
  | thrown | ret => rfl
  | eval ρ e k =>
    cases e with
    | var =>
      obtain ⟨_, hit⟩ := safe.1.variable
      simp [external, hit]
    | call =>
      obtain ⟨outside, ⟨_, _, hit, _⟩, _⟩ := safe.1.callee
      simp [external, outside, hit]
    | prim =>
      have h := clean.1
      simp only [check, Bool.and_eq_true] at h
      simp [external, h.1]
    | _ => rfl
  | args ρ target done es k =>
    cases target with
    | direct g =>
      obtain ⟨_, _, hit, _⟩ := safe.1
      rw [hit]
      rfl
    | prim op =>
      have h : localOp op = true := clean.1
      simp [external, h]

theorem no_access (closed : Closed p) (scope : Scoped p) (iso : Isolated p)
    (hf : f ∈ p) (path : Scope.Visited p f vs s) : external p s = false := by
  have initial : Clean (start f vs) := ⟨iso f hf, trivial⟩
  apply internal (path.safe closed scope hf)
  rcases path with rfl | later
  · exact initial
  induction later with
  | single step => exact preserve iso (Scope.initial closed scope hf vs) initial step
  | tail path step ih =>
    exact preserve iso (Scope.Visited.safe (.inr path) closed scope hf) ih step

-- A host may read and mutate its state and even choose the machine's
-- next instruction, or reject the request. Include rejected attempts
-- in the trace. Returning a constant would not by itself imply purity.
abbrev Host (σ : Type) := State → σ → Option State × σ

def execute {σ : Type} (p : Program) (host : Host σ) :
    Nat → State → σ → Result × σ × List State
  | 0, s, w => (run p 0 s, w, [])
  | n + 1, s, w =>
    match final s with
    | some c => (.done c, w, [])
    | none =>
      if external p s then
        match host s w with
        | (none, w') => (.unsupported, w', [s])
        | (some t, w') =>
          let (result, after, trace) := execute p host n t w'
          (result, after, s :: trace)
      else
        match tick p s with
        | none => (.unsupported, w, [])
        | some t => execute p host n t w

variable {σ : Type}

theorem execute_eq (closed : Closed p) (scope : Scoped p) (iso : Isolated p)
    (safe : Scope.Safe p s) (clean : Clean s) (host : Host σ) (w : σ) (fuel : Nat) :
    execute p host fuel s w = (run p fuel s, w, []) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [execute, run, internal safe clean, Bool.false_eq_true, ↓reduceIte]
    cases final s with
    | some => rfl
    | none =>
      cases eq : tick p s with
      | none => rfl
      | some t =>
        have step := tick_step eq
        exact ih (Scope.preserve closed scope safe step) (preserve iso safe clean step)

theorem isolated (closed : Closed p) (scope : Scoped p) (iso : Isolated p)
    (hf : f ∈ p) (vs : List Value) (host : Host σ) (w : σ) (fuel : Nat) :
    execute p host fuel (start f vs) w = (run p fuel (start f vs), w, []) :=
  execute_eq closed scope iso (Scope.initial closed scope hf vs)
    ⟨iso f hf, trivial⟩ host w fuel

end ECMA.Purity
