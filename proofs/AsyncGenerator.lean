import Promise
import Generator

/- ECMAScript 2025 §§14.10.1, 27.5.3.7 and 27.6. One validated async
   generator, one realm, intact intrinsic promises. The host reserves a
   fresh interval of references and private resume tags from nextRef,
   with no external access to pending resolving functions. Iterator
   results have ordinary, non-thenable prototypes. Object actions may
   change the heap and throw. Synchronous re-entry through a host action,
   custom generator brands and yield* delegation are outside this model.
   None denotes a missing transition, never a rejected promise. -/
namespace ECMA.AsyncGenerators
open Objects
open Generators (Request Exit IteratorResult Reply)
open Promises (Outcome Host Resolver)

-- A rejected return can carry a host error as well as a thrown value.
inductive Input where
  | next (value : Val)
  | returned (value : Val)
  | raised (reason : Abrupt)

inductive Body where
  | finish (exit : Exit)
  | pause (value : Val) (resume : Input → Body)
  | wait (value : Val) (resume : Outcome → Body)
  | action (op : Action Val) (resume : Outcome → Body)

namespace Body

def done : Body := .finish .normal
def raise (e : Abrupt) : Body := .finish (.raised e)

def perform (op : Action Val) (k : Val → Body) : Body :=
  .action op fun
    | .ok v => k v
    | .error e => raise e

def awaitValue (v : Val) (k : Val → Body) : Body :=
  .wait v fun
    | .ok x => k x
    | .error e => raise e

-- An explicit return expression awaits its value before it leaves the
-- body. An injected return below has already been unwrapped at resume.
def ret (v : Val) : Body := awaitValue v fun x => .finish (.returned x)

def yield (v : Val) (k : Val → Body) : Body :=
  awaitValue v fun x => .pause x fun
    | .next a => k a
    | .returned a => .finish (.returned a)
    | .raised e => raise e

def bindExit (body : Body) (k : Exit → Body) : Body :=
  match body with
  | .finish x => k x
  | .pause v next => .pause v fun r => (next r).bindExit k
  | .wait v next => .wait v fun r => (next r).bindExit k
  | .action op next => .action op fun r => (next r).bindExit k

def tryCatch (body : Body) (handler : Abrupt → Body) : Body :=
  body.bindExit fun
    | .raised e => handler e
    | other => .finish other

def tryFinally (body cleanup : Body) : Body :=
  body.bindExit fun saved => cleanup.bindExit fun
    | .normal => .finish saved
    | other => .finish other

end Body

-- Promise capability and fresh reference for a possible iterator result.
structure Entry where
  request : Request
  pair : Resolver
  resultRef : Ref

structure Response where
  entry : Entry
  reply : Reply

-- A waiting state has a distinguished head. No request can replace it.
-- During body Await the state remains executing. AwaitReturn instead
-- pauses the completed generator's queue-draining loop.
inductive Phase where
  | suspendedStart (body : Body)
  | suspendedYield (resume : Input → Body)
  | executing (tag : Nat) (k : Outcome → Body) (head : Entry) (tail : List Entry)
  | awaitingReturn (tag : Nat) (head : Entry) (tail : List Entry)
  | completed

def Phase.queue : Phase → List Entry
  | .executing _ _ head tail | .awaitingReturn _ head tail => head :: tail
  | _ => []

def Phase.tag : Phase → Option Nat
  | .executing tag _ _ _ | .awaitingReturn tag _ _ => some tag
  | _ => none

structure Runtime where
  world : Promises.State
  nextRef : Ref
  history : List Response := []

structure State extends Runtime where
  phase : Phase

def start (body : Body) (nextRef : Ref) (world : Promises.State := {}) : State :=
  ⟨⟨world, nextRef, []⟩, .suspendedStart body⟩

def valueKey : Key := .str [118, 97, 108, 117, 101]
def doneKey : Key := .str [100, 111, 110, 101]

def iteratorObject (r : IteratorResult) : Obj :=
  { props := [(valueKey, {kind := .data r.value true}),
              (doneKey, {kind := .data (.bool r.done) true})] }

-- CompleteStep resolves with the wrapper, never with r.value directly.
def complete (host : Host) (entry : Entry) (reply : Reply) (s : Promises.State) :
    Option Promises.State := do
  _root_.guard (s.cells entry.pair.cell == some (entry.pair.promise, false))
  match reply with
  | .error e => Promises.reject entry.pair e s
  | .ok r =>
    _root_.guard (entry.resultRef != entry.pair.promise && (s.promises entry.resultRef).isNone)
    let world := {s with heap := put s.heap entry.resultRef (iteratorObject r)}
    Promises.resolve host entry.pair (.ref entry.resultRef) world

inductive Work where
  | body (body : Body)
  | awaitReturn (v : Val)

-- AsyncGeneratorUnwrapYieldResumption awaits only an external return.
-- A rejection becomes a throw at the suspension point, within the scope
-- of the generator's own catch and finally continuations.
def unwrap (k : Input → Body) : Request → Work
  | .next v => .body (k (.next v))
  | .throw v => .body (k (.raised (.thrown v)))
  | .return v => .body (.wait v fun
    | .ok a => k (.returned a)
    | .error e => k (.raised e))

def drain : Request → Work
  | .next _ => .body .done
  | .throw reason => .body (.raise (.thrown reason))
  | .return v => .awaitReturn v

def initial (body : Body) : Request → Work
  | .next _ => .body body
  | other => drain other

inductive After where
  | yielded (k : Input → Body)
  | completed

def After.idle : After → Phase
  | .yielded k => .suspendedYield k
  | .completed => .completed

def After.resume : After → Request → Work
  | .yielded k => unwrap k
  | .completed => drain

inductive Boundary where
  | awaiting (value : Val) (resume : Option (Outcome → Body))
  | ready (reply : Reply) (next : After)

def runBody (body : Body) (s : Promises.State) : Option (Boundary × Promises.State) :=
  match body with
  | .finish e => some (.ready e.reply .completed, s)
  | .pause value k => some (.ready (.ok ⟨value, false⟩) (.yielded k), s)
  | .wait v k => some (.awaiting v (some k), s)
  | .action op k => do
    let out ← op s.heap
    runBody (k out.result) (s.objects out)

def advance (work : Work) (s : Promises.State) : Option (Boundary × Promises.State) :=
  match work with
  | .body b => runBody b s
  | .awaitReturn v => some (.awaiting v none, s)

-- One activation can complete several queued requests synchronously.
-- The recursion decreases the queue only after recording its head.
def drive (host : Host) (head : Entry) (work : Work) (r : Runtime)
    (tail : List Entry) : Option State := do
  let (boundary, world) ← advance work r.world
  match boundary with
  | .awaiting value resume =>
    let (promise, world) ← Promises.promiseResolve host r.nextRef value world
    let world ← Promises.subscribe promise r.nextRef world
    let phase := match resume with
      | some k => Phase.executing r.nextRef k head tail
      | none => Phase.awaitingReturn r.nextRef head tail
    some ⟨{ r with world, nextRef := r.nextRef + 1 }, phase⟩
  | .ready reply next =>
    let world ← complete host head reply world
    let updated : Runtime := {r with world, history := r.history ++ [⟨head, reply⟩]}
    match tail with
    | [] => some ⟨updated, next.idle⟩
    | e :: es => drive host e (next.resume e.request) updated es

def enqueue (host : Host) (phase : Phase) (e : Entry) (r : Runtime) : Option State :=
  match phase with
  | .suspendedStart b => drive host e (initial b e.request) r []
  | .suspendedYield k => drive host e (unwrap k e.request) r []
  | .completed => drive host e (drain e.request) r []
  | .executing tag k head tail => some ⟨r, .executing tag k head (tail ++ [e])⟩
  | .awaitingReturn tag head tail => some ⟨r, .awaitingReturn tag head (tail ++ [e])⟩

def send (host : Host) (req : Request) (s : State) : Option (Ref × State) := do
  let (pair, world) ← Promises.create s.nextRef s.world
  let entry := Entry.mk req pair (s.nextRef + 1)
  let updated := {s.toRuntime with world, nextRef := s.nextRef + 2}
  some (s.nextRef, ← enqueue host s.phase entry updated)

def returned : Outcome → Body
  | .ok v => .finish (.returned v)
  | .error e => .raise e

-- A composed host may route a tagged promise reaction to this function
-- directly, after installing the world returned by Promises.step.
def deliver (host : Host) (tag : Nat) (out : Outcome) (s : State) : Option State :=
  match s.phase with
  | .executing expected k head tail =>
    if tag = expected then drive host head (.body (k out)) s.toRuntime tail else none
  | .awaitingReturn expected head tail =>
    if tag = expected then drive host head (.body (returned out)) s.toRuntime tail else none
  | _ => none

def step (host : Host) (s : State) : Option State := do
  let (world, message) ← Promises.step host s.world
  let updated := {s with world}
  match message with
  | none => some updated
  | some (tag, out) => deliver host tag out updated

end ECMA.AsyncGenerators
