import EcmaPurity

/- An additional host policy for typed calls. ECMA-262 (2025) §10.4.3.4
   StringCreate installs length as a non-configurable own data property.
   Delay that single read until after the receiver is evaluated. A getter
   inherited by another primitive can then still transfer control to the
   host. No claim here covers arbitrary untyped calls to a text function. -/
namespace ECMA.Purity.Text
open Primitive

def permitted (op : Intrinsic) (es : List Expr) : Bool :=
  if op == .length then es.length == 1 else localOp op

-- Enforce the syntactic restriction on every path through every procedure,
-- including unreachable code. A second check covers executed receivers.
mutual
  def check : Expr → Bool
    | .lit _ | .var _ => true
    | .una _ a => check a
    | .bin _ a b | .bind _ a b => check a && check b
    | .cond c a b => check c && check a && check b
    | .call _ args => arguments args
    | .prim op args => permitted op args && arguments args

  def arguments : List Expr → Bool
    | [] => true
    | a :: as => check a && arguments as
end

def Approved (p : Program) : Prop := ∀ f ∈ p, check f.body = true
instance (p : Program) : Decidable (Approved p) := by unfold Approved; infer_instance

-- While computing the receiver, all accesses inside it remain checked.
-- At dispatch the machine stores evaluated arguments in reverse order.
def dispatch (target : CallTarget) (done : List Value) (rest : List Expr) : Bool :=
  match target with
  | .direct f => f.isSome
  | .prim .length =>
    match done, rest with
    | [], [_] | [.str _], [] => true
    | _, _ => false
  | .prim op => localOp op

def external (p : Program) : State → Bool
  | .eval _ (.prim op args) _ => !permitted op args
  | .args _ target done rest _ => !dispatch target done rest
  | s => Purity.external p s

variable {p : Program} {s t : State} {c : Completion} {f : Proc} {vs : List Value}

theorem length_iff (p : Program) (ρ : Env) (done : List Value) (k : Stack) :
    external p (.args ρ (.prim .length) done [] k) = false ↔
      ∃ units, done = [.str units] := by
  cases done with
  | nil => simp [external,dispatch]
  | cons v rest => cases v <;> cases rest <;> simp [external,dispatch]

theorem internal_of_strict (ok : Purity.external p s = false) : external p s = false := by
  cases s with
  | eval ρ e k =>
    cases e <;> try exact ok
    rename_i op args
    cases op <;> first | rfl | contradiction
  | args ρ target done rest k =>
    cases target with
    | direct callee => cases callee <;> first | rfl | contradiction
    | prim op => cases op <;> first | rfl | contradiction
  | ret | thrown => rfl

-- A successful derivation carries evidence at every machine transition.
inductive CleanRun (p : Program) : State → Completion → Prop where
  | done : CleanRun p (.ret v []) (.ok v)
  | abrupt : CleanRun p (.thrown err) (.error err)
  | step {s t : State} {c : Completion} (internal : external p s = false) (head : Step p s t) (tail : CleanRun p t c) :
      CleanRun p s c

theorem CleanRun.forget (trace : CleanRun p s c) : Red p s c := by
  induction trace with
  | done => exact .done
  | abrupt => exact .abrupt
  | step _ head _ ih => exact .step head ih

theorem CleanRun.tail (trace : CleanRun p s c) (head : Step p s t) : CleanRun p t c := by
  cases trace with
  | done | abrupt => cases head
  | step _ actual rest => exact head.unique actual ▸ rest

theorem CleanRun.visited (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs s) : CleanRun p s c := by
  rcases path with rfl | later
  · exact trace
  induction later with
  | single head => exact trace.tail head
  | tail _ head ih => exact ih.tail head

theorem CleanRun.no_access (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs s) : external p s = false := by
  cases trace.visited path with
  | done | abrupt => rfl
  | step internal _ _ => exact internal

theorem CleanRun.receiver {done : List Value} (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs (.args ρ (.prim .length) done [] k)) :
    ∃ units, done = [.str units] :=
  (length_iff _ _ _ _).mp (trace.no_access path)

-- Keep the same arbitrary host interface and rejection trace. A checked
-- access to length on a primitive string cannot invoke the host.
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

theorem CleanRun.unchanged (trace : CleanRun p s c) {σ : Type} (host : Host σ)
    (w : σ) (fuel : Nat) : execute p host fuel s w = (run p fuel s,w,[]) := by
  induction trace generalizing fuel with
  | done | abrupt => cases fuel <;> rfl
  | step internal head _ ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [execute,run,head.incomplete,internal,Bool.false_eq_true,ite_false,head.tick_eq]
      exact ih fuel

end ECMA.Purity.Text
