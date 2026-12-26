import PromiseLaws
import Generator

/- ECMAScript 2025 §§27.7.5.1–3 and 14.15.3. Bodies are finite trees
   of continuations. They share object effects, completion records and a
   promise job queue with the generator and promise models. The first
   segment runs synchronously in the caller. Every await suspends.

   The host uses the single-realm Promise assumptions of Promise.lean.
   References starting at fresh and continuation tags starting at
   nextTag are reserved for this machine. One reference is reserved at
   each await, even when PromiseResolve reuses a native promise. Foreign
   tags must be routed by the caller before dispatching the next job.
   Operations can change the object heap and throw. They cannot directly
   alter promise internals. Absence of a transition means an unsupported
   operation, invalid allocation, unknown delivery, or empty queue. -/
namespace ECMA.AsyncFunctions
open Objects

inductive Body where
  | finish (exit : Generators.Exit)
  | wait (value : Val) (resume : Promises.Outcome → Body)
  | effect (op : Action Val) (resume : Promises.Outcome → Body)
  | spawn (child : Body) (resume : Val → Body)

namespace Body

def done : Body := .finish .normal
def ret (v : Val) : Body := .finish (.returned v)
def raise (err : Abrupt) : Body := .finish (.raised err)

def continueWith (next : Val → Body) : Promises.Outcome → Body
  | .ok v => next v
  | .error e => raise e

def awaiting (v : Val) (next : Val → Body) : Body := .wait v (continueWith next)
def perform (op : Action Val) (next : Val → Body) : Body := .effect op (continueWith next)

-- An exception in a spawned function belongs to its own promise. Only
-- the parent continuation is inside the surrounding catch or finally.
def bindExit (body : Body) (k : Generators.Exit → Body) : Body :=
  match body with
  | .finish e => k e
  | .wait v next => .wait v fun out => (next out).bindExit k
  | .effect op next => .effect op fun out => (next out).bindExit k
  | .spawn child next => .spawn child fun v => (next v).bindExit k

def followedBy (body tail : Body) := body.bindExit fun
  | .normal => tail
  | abrupt => .finish abrupt

def tryCatch (body : Body) (handler : Abrupt → Body) := body.bindExit fun
  | .raised err => handler err
  | other => .finish other

def restore (saved : Generators.Exit) : Generators.Exit → Body
  | .normal => .finish saved
  | abrupt => .finish abrupt

def tryFinally (body cleanup : Body) :=
  body.bindExit fun saved => cleanup.bindExit (restore saved)

end Body

structure Suspension where
  pair : Promises.Resolver
  next : Promises.Outcome → Body

structure State where
  world : Promises.State := {}
  fresh : Ref := 1
  nextTag : Nat := 0
  suspended : Nat → Option Suspension := fun _ => none

def State.save (s : State) (frame : Suspension) (world : Promises.State) : State :=
  { world
    fresh := s.fresh + 1
    nextTag := s.nextTag + 1
    suspended := fun tag => if tag = s.nextTag then some frame else s.suspended tag }

def State.clear (s : State) (tag : Nat) : State :=
  {s with suspended := fun t => if t = tag then none else s.suspended t}

def allocate (s : State) : Option (Promises.Resolver × State) := do
  let (pair, world) ← Promises.create s.fresh s.world
  return (pair, {s with world, fresh := s.fresh + 1})

def exitOutcome : Generators.Exit → Promises.Outcome
  | .normal => .ok .undef
  | .returned v => .ok v
  | .raised err => .error err

def suspend (host : Promises.Host) (frame : Suspension) (v : Val) (s : State) : Option State := do
  _root_.guard (s.suspended s.nextTag).isNone
  let (p, world) ← Promises.promiseResolve host s.fresh v s.world
  let world ← Promises.subscribe p s.nextTag world
  return s.save frame world

def runSegment (host : Promises.Host) (pair : Promises.Resolver) (body : Body) (s : State) :
    Option State := do
  match body with
  | .finish exit =>
    let world ← Promises.forward host pair (exitOutcome exit) s.world
    return {s with world}
  | .wait v next => suspend host ⟨pair, next⟩ v s
  | .effect op next =>
    let result ← op s.world.heap
    runSegment host pair (next result.result) {s with world := s.world.objects result}
  | .spawn child next =>
    let (childPair, entered) ← allocate s
    let returned ← runSegment host childPair child entered
    runSegment host pair (next (.ref childPair.promise)) returned

def start (host : Promises.Host) (body : Body) (s : State) : Option (Ref × State) := do
  let (pair, entered) ← allocate s
  return (pair.promise, ← runSegment host pair body entered)

-- Pop a frame before running its continuation. A nested await gets a
-- fresh tag even when both await expressions refer to the same promise.
def deliver (host : Promises.Host) (tag : Nat) (out : Promises.Outcome) (s : State) :
    Option State := do
  _root_.guard (tag < s.nextTag)
  let frame ← s.suspended tag
  runSegment host frame.pair (frame.next out) (s.clear tag)

def route (host : Promises.Host) (s : State) (msg : Option Promises.Resume) :
    Option (State × Option Promises.Resume) := do
  let some (tag, out) := msg | return (s, none)
  if (s.suspended tag).isSome then
    return (← deliver host tag out s, none)
  return (s, msg)

def step (host : Promises.Host) (s : State) : Option (State × Option Promises.Resume) := do
  let (world, msg) ← Promises.step host s.world
  route host {s with world} msg

-- Execute exactly the specified number of jobs on a closed queue. An
-- external continuation requires the caller to use step and route it.
def advance (host : Promises.Host) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do
    let (s, none) ← step host s | none
    advance host n s

def run (host : Promises.Host) (body : Body) (n : Nat) (s : State) : Option (Ref × State) := do
  let (p, entered) ← start host body s
  return (p, ← advance host n entered)

end ECMA.AsyncFunctions
