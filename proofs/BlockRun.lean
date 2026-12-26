import EffectTraces

/- Unlabelled control flow for closed bigint procedures. Expression evaluation
   uses the untyped ECMAScript reduction relation. A completed return is
   separate from a thrown value, an implicit runtime error, and fallthrough.
   See ECMA-262 (2025) §6.2.4 and §14.15. -/
namespace ECMA.Blocks
open Primitive
open Effect (Store Trace put)

inductive Term where
  | big (n : Int)
  | bool (v : Bool)
  | var (x : Ident)
  | una (op : Unary) (e : Term)
  | bin (op : Source.Scalar.Binary) (l r : Term)
  | cond (c y n : Term)
  deriving DecidableEq

def Term.expr : Term → Expr
  | .big n => .lit (.big n)
  | .bool b => .lit (.bool b)
  | .var x => .var x
  | .una op e => .una op e.expr
  | .bin op a b => .bin op a.expr b.expr
  | .cond c a b => .cond c.expr a.expr b.expr

inductive Exit where
  | normal
  | returned (v : Int)
  | raised (v : Int)
  | fault (e : Error)
  deriving DecidableEq, Repr

structure Outcome where
  store : Store
  exit : Exit
  writes : Trace

inductive Action where
  | discard
  | assign (name : Ident)
  | ret
  | raise
  deriving DecidableEq

-- Reading the right hand side can itself throw. A failed assignment
-- leaves the binding unchanged and contributes no write to the trace.
def act (s : Store) (a : Action) : Completion → Option Outcome
  | .error err => some ⟨s,.fault err,[]⟩
  | .ok v => match a, v with
    | .discard, _ => some ⟨s,.normal,[]⟩
    | .assign x, .big n => some ⟨put s x n,.normal,[(x,n)]⟩
    | .ret, .big n => some ⟨s,.returned n,[]⟩
    | .raise, .big n => some ⟨s,.raised n,[]⟩
    | _, _ => none

inductive Resume where
  | next
  | handle
  | cleanup
  deriving DecidableEq

def Resume.runs : Resume → Exit → Bool
  | .next, .normal | .handle, .raised _ | .handle, .fault _ | .cleanup, _ => true
  | _, _ => false

def Resume.finish (mode : Resume) (pending : Outcome) (last : Outcome) : Outcome :=
  ⟨last.store, if mode == .cleanup && last.exit == .normal then pending.exit else last.exit,
    pending.writes ++ last.writes⟩

inductive Cmd where
  | skip
  | action (a : Action) (e : Term)
  | branch (test : Term) (yes no : Cmd)
  | seq (mode : Resume) (first second : Cmd)
  deriving DecidableEq

def run (names : List Ident) (s : Store) : Cmd → Option Outcome
  | .skip => some ⟨s,.normal,[]⟩
  | .action a e => (Effect.evaluate names [] s e.expr).bind (act s a)
  | .branch test yes no => do
    match ← Effect.evaluate names [] s test.expr with
    | .ok v => if truthy v then run names s yes else run names s no
    | .error err => some ⟨s,.fault err,[]⟩
  | .seq mode first second => do
    let pending ← run names s first
    if mode.runs pending.exit then
      return mode.finish pending (← run names pending.store second)
    else return pending

inductive Exec (names : List Ident) : Store → Cmd → Outcome → Prop where
  | skip : Exec names s .skip ⟨s,.normal,[]⟩
  | action (eval : Effect.Evaluates names [] s e.expr c) (done : act s a c = some out) :
      Exec names s (.action a e) out
  | yes (eval : Effect.Evaluates names [] s test.expr (.ok v)) (cond : truthy v = true)
      (body : Exec names s t out) : Exec names s (.branch test t f) out
  | no (eval : Effect.Evaluates names [] s test.expr (.ok v)) (cond : truthy v = false)
      (body : Exec names s f out) : Exec names s (.branch test t f) out
  | fault (eval : Effect.Evaluates names [] s test.expr (.error e)) :
      Exec names s (.branch test t f) ⟨s,.fault e,[]⟩
  | stop (body : Exec names s first out) (stop : mode.runs out.exit = false) :
      Exec names s (.seq mode first second) out
  | proceed (body : Exec names s first pending) (go : mode.runs pending.exit = true)
      (next : Exec names pending.store second last) :
      Exec names s (.seq mode first second) (mode.finish pending last)

variable {names : List Ident} {s : Store} {body : Cmd} {out other : Outcome}

theorem Exec.complete (h : Exec names s body out) : run names s body = some out := by
  induction h with
  | skip => rfl
  | action eval done =>
    rw [run,show Effect.evaluate _ _ _ _ = some _ from Effect.Continuation.complete eval]
    exact done
  | yes eval cond _ ih | no eval cond _ ih =>
    rw [run,show Effect.evaluate _ _ _ _ = some _ from Effect.Continuation.complete eval]
    simp [cond, ih]
  | fault eval =>
    rw [run,show Effect.evaluate _ _ _ _ = some _ from Effect.Continuation.complete eval]
    rfl
  | stop _ stop ih => simp [run, ih, stop]
  | proceed _ go _ left right => simp [run, left, go, right]

theorem sound (h : run names s body = some out) : Exec names s body out := by
  induction body generalizing s out with
  | skip =>
    cases Option.some.inj h
    exact .skip
  | action a e =>
    rw [run] at h
    obtain ⟨c,read,done⟩ := Option.bind_eq_some_iff.mp h
    exact .action (Effect.evaluate_sound read) done
  | branch test t f yes no =>
    rw [run] at h
    obtain ⟨c,read,rest⟩ := Option.bind_eq_some_iff.mp h
    cases c with
    | ok v =>
      cases cond : truthy v
      · exact .no (Effect.evaluate_sound read) cond (no (by simpa [cond] using rest))
      · exact .yes (Effect.evaluate_sound read) cond (yes (by simpa [cond] using rest))
    | error err =>
      cases Option.some.inj rest
      exact .fault (Effect.evaluate_sound read)
  | seq mode first second left right =>
    rw [run] at h
    obtain ⟨pending,start,rest⟩ := Option.bind_eq_some_iff.mp h
    cases go : mode.runs pending.exit
    · have same : pending = out := by simpa [go] using rest
      subst out
      exact .stop (left start) go
    · simp only [go, ite_true, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at rest
      obtain ⟨last,done,rfl⟩ := rest
      exact .proceed (left start) go (right done)

theorem run_iff : run names s body = some out ↔ Exec names s body out :=
  ⟨sound,Exec.complete⟩

theorem Exec.deterministic (h : Exec names s body out) (k : Exec names s body other) :
    out = other := Option.some.inj (h.complete.symm.trans k.complete)

theorem Exec.replay (h : Exec names s body out) : out.store = Effect.replay s out.writes := by
  induction h with
  | skip | fault => rfl
  | action _ done =>
    unfold act at done
    split at done
    · cases done; rfl
    · split at done <;> cases done <;> rfl
  | yes _ _ _ ih | no _ _ _ ih | stop _ _ ih => exact ih
  | proceed _ _ _ left right =>
    simpa only [Resume.finish, Effect.replay_append, ← left] using right

def Cmd.targets : Cmd → List Ident
  | .action (.assign x) _ => [x]
  | .branch _ a b | .seq _ a b => a.targets ++ b.targets
  | _ => []

theorem Exec.written (h : Exec names s body out) :
    ∀ event ∈ out.writes, event.1 ∈ body.targets := by
  induction h with
  | skip | fault => simp
  | action _ done =>
    unfold act at done
    split at done
    · cases done; simp
    · split at done <;> cases done <;> simp [Cmd.targets]
  | yes _ _ _ ih | stop _ _ ih =>
    exact fun event mem => List.mem_append_left _ (ih event mem)
  | no _ _ _ ih => exact fun event mem => List.mem_append_right _ (ih event mem)
  | proceed _ _ _ left right =>
    intro event mem
    rcases List.mem_append.mp mem with a|b
    · exact List.mem_append_left _ (left event a)
    · exact List.mem_append_right _ (right event b)

theorem Exec.frame (h : Exec names s body out) (x : Ident) (outside : x ∉ body.targets) :
    out.store x = s x := by
  rw [h.replay]
  exact Effect.replay_frame s out.writes x fun ev mem eq => outside (eq ▸ h.written ev mem)

variable {first second : Cmd} {pending last : Outcome}

theorem Exec.finally_normal (start : Exec names s first pending)
    (finish : Exec names pending.store second last) (ok : last.exit = .normal) :
    Exec names s (.seq .cleanup first second) ⟨last.store, pending.exit, pending.writes ++ last.writes⟩ := by
  have h := Exec.proceed (mode := .cleanup) start (by cases pending.exit <;> rfl) finish
  simpa [Resume.finish, ok] using h

theorem Exec.finally_override (start : Exec names s first pending)
    (finish : Exec names pending.store second last) (abrupt : last.exit ≠ .normal) :
    Exec names s (.seq .cleanup first second) ⟨last.store, last.exit, pending.writes ++ last.writes⟩ := by
  have h := Exec.proceed (mode := .cleanup) start (by cases pending.exit <;> rfl) finish
  simpa [Resume.finish, abrupt] using h

theorem Exec.try_catch_return (start : Exec names s first pending)
    (ret : pending.exit = .returned v) : Exec names s (.seq .handle first second) pending :=
  .stop start (by rw [ret]; rfl)

theorem Exec.try_catch_error (start : Exec names s first pending)
    (fault : pending.exit = .fault e) (handler : Exec names pending.store second last) :
    Exec names s (.seq .handle first second) ⟨last.store, last.exit, pending.writes ++ last.writes⟩ :=
  .proceed start (by rw [fault]; rfl) handler

end ECMA.Blocks
