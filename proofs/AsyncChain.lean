import AsyncChainStep

/- Return-position native chains, with ECMA-262 §§14.15.3 and 27.7.5.
   There is one async invocation, one FIFO queue and no outside jobs.
   A catch has no binding and uses the original argument. An empty
   finally restores the saved completion. A return or throw overrides
   it. In a bare return the body completes before the adopted rejection.
   Only an await turns that rejection into a throw at the return site. -/
namespace ECMA.AsyncChains
open Objects Promises PromiseChains
open AsyncFunctions (Body)

structure Control where
  waited : Bool
  catcher : Option ActionCode
  cleanup : Option Cleanup
  deriving DecidableEq

def exit : PromiseChains.Result → Generators.Exit
  | .success n => .returned (.big n)
  | .failure e => .raised (.thrown (.big e))

def Control.recover (c : Control) (env : Effect.Store) (input : PromiseChains.Result) :=
  match input, c.catcher with
  | .failure _, some handler => handler.eval env
  | _, _ => input

theorem Control.recover_success (c : Control) (env : Effect.Store) (y : Int) :
    c.recover env (.success y) = .success y := rfl

theorem Control.recover_failure (c : Control) (env : Effect.Store) (e : Int) :
    c.recover env (.failure e) = match c.catcher with
      | some handler => handler.eval env
      | none => .failure e := by
  cases h : c.catcher <;> simp [recover,h]

theorem Control.recover_branch (c : Control) (env : Effect.Store)
    (p : Prop) [Decidable p] (a b : PromiseChains.Result) :
    c.recover env (if p then a else b) = if p then c.recover env a else c.recover env b := by
  split <;> rfl

def Control.restore (c : Control) (env : Effect.Store) (saved : PromiseChains.Result) :=
  match c.cleanup with
  | some (.body code) => code.eval env
  | _ => saved

def Control.eval (c : Control) (env : Effect.Store) (input : PromiseChains.Result) :=
  if c.waited then c.restore env (c.recover env input) else input

def Control.protect (c : Control) (env : Effect.Store) (body : Body) :=
  let caught := match c.catcher with
    | some handler => body.tryCatch fun _ => .finish (exit (handler.eval env))
    | none => body
  match c.cleanup with
  | none => caught
  | some .empty => caught.tryFinally .done
  | some (.body code) => caught.tryFinally (.finish (exit (code.eval env)))

def Control.body (c : Control) (env : Effect.Store) (p : Ref) :=
  c.protect env (if c.waited then .awaiting (.ref p) .ret else .ret (.ref p))

def Control.resume (c : Control) (env : Effect.Store) (out : Outcome) :=
  c.protect env (Body.continueWith Body.ret out)

def Control.transparent (c : Control) :=
  match c.cleanup with
  | some (.body _) => false
  | _ => true

-- Bare returns insert a thenable job behind the initial reaction. The
-- first stage currently supports then or catch. Later stages and all
-- awaited chains support arbitrary successful or throwing finally links.
-- An overriding bare finally could also leave the discarded inner
-- promise unhandled, outside the host model.
def directHead : List Stage → Bool
  | .cleanup _ :: _ => false
  | _ => true

def Control.permits (c : Control) (stages : List Stage) : Bool :=
  c.waited || (c.transparent && directHead stages)

theorem Control.waiting {c : Control} (waited : c.waited = true) (env : Effect.Store) (p : Ref) :
    c.body env p = .wait (.ref p) (c.resume env) := by
  unfold body
  rw [ite_eq_left waited]
  cases c with
  | mk _ catcher cleanup =>
    cases catcher <;> cases cleanup with
    | none => rfl
    | some code => cases code <;> rfl

theorem Control.bare {c : Control} (direct : c.waited = false)
    (normal : c.transparent = true) (env : Effect.Store) (p : Ref) :
    c.body env p = .ret (.ref p) := by
  unfold body
  rw [ite_eq_right (by simp [direct])]
  unfold transparent at normal
  unfold protect
  split <;> split <;> simp_all [Body.ret,Body.tryFinally,Body.tryCatch,Body.bindExit,
    Body.done,Body.restore]

theorem Control.continued (c : Control) (env : Effect.Store) (input : PromiseChains.Result) :
    c.resume env input.outcome = .finish (exit (c.restore env (c.recover env input))) := by
  cases c with
  | mk waited catcher cleanup =>
    cases input <;> cases catcher <;> cases cleanup with
    | none => rfl
    | some code =>
      cases code with
      | empty => rfl
      | body code =>
        simp only [resume,protect,restore]
        cases code.eval env <;> rfl

theorem exit_outcome (input : PromiseChains.Result) :
    AsyncFunctions.exitOutcome (exit input) = input.outcome := by cases input <;> rfl

/- Record queue lengths before dispatch. These boundaries are relevant
   when observing through a sequence of externally queued microtask
   markers. A nonthrowing finally takes four distinct dispatches. -/
structure Segment where
  depths : List Nat
  world : World

def Segment.prepend (depths : List Nat) (segment : Segment) : Segment :=
  {segment with depths := depths ++ segment.depths}

def cost (env : Effect.Store) : List Stage → Nat
  | [] => 0
  | .action _ :: rest => 1 + cost env rest
  | .cleanup code :: rest =>
    1 + (match code.eval env with | .ok _ => 3 | .error _ => 0) + cost env rest

def stages (env : Effect.Store) (links : List Link) : List Stage → World → Option Segment
  | [], s => some ⟨[],s⟩
  | .action _ :: rest, s => do
    let t ← one (host env links) s
    return (← stages env links rest t).prepend [s.jobs.length]
  | .cleanup code :: rest, s => do
    let turns ← cleanupTurns s (code.eval env)
    let depths := s.jobs.length :: turns.previous.map (fun t => t.jobs.length)
    return (← stages env links rest turns.last).prepend depths

-- In the direct case the initial thenable job runs after the first
-- then/catch job, or first if there are no links. The remaining stages
-- see an adoption reaction registered on the last promise.
def direct (env : Effect.Store) (links : List Link) (chain : List Stage) (s : World) :
    Option Segment := do
  let h := host env links
  match chain with
  | [] =>
    let t ← one h s
    return ⟨[s.jobs.length],t⟩
  | .action _ :: rest =>
    let t ← one h s
    let u ← one h t
    return (← stages env links rest u).prepend [s.jobs.length,t.jobs.length]
  | .cleanup _ :: _ => none

def progress (env : Effect.Store) (chain : List Stage) (c : Control) (s : World) :=
  let links := chain.map Stage.link
  if c.waited then stages env links chain s else direct env links chain s

structure Report where
  target : Ref
  final : AsyncFunctions.State
  depths : List Nat

def begin (env : Effect.Store) (chain : List Stage) (c : Control) (s : World) :=
  AsyncFunctions.start (host env (chain.map Stage.link)) (c.body env (promise chain.length))
    {world := s,fresh := promise s.next}

def finish (h : Host) (target : Ref) (entered : AsyncFunctions.State) (segment : Segment) :
    Option Report := do
  let (final, none) ← AsyncFunctions.step h {entered with world := segment.world} | none
  return ⟨target,final,segment.depths ++ [segment.world.jobs.length]⟩

def run (env : Effect.Store) (input : PromiseChains.Result) (chain : List Stage) (c : Control) :
    Option Report := do
  _root_.guard (c.permits chain)
  let links := chain.map Stage.link
  let s ← PromiseChains.start env input links
  let (target,entered) ← begin env chain c s
  let segment ← progress env chain c entered.world
  finish (host env links) target entered segment

def steps (env : Effect.Store) (chain : List Stage) (c : Control) :=
  cost env chain + (if c.waited then 1 else 2)

end ECMA.AsyncChains
