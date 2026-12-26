import ObjectOrdinary

/- ECMA-262 (2025), §§27.2.1–2, 27.2.4.7.1 and 27.2.5.4.1.
   A single realm with the intrinsic Promise constructor, species and
   prototype methods intact, with no per-promise overrides of then or
   constructor. The caller supplies fresh references disjoint from live
   objects and the reserved intrinsic host.promiseThen. Other thenables
   expose ordinary properties. Host callbacks
   below can change the object heap or throw. The host keeps one FIFO
   promise job queue. Rejection tracking and realm changes are outside
   this model. No result denotes an unsupported transition or an empty
   queue, never a JavaScript rejection. -/
namespace ECMA.Promises
open Objects

abbrev Outcome := Except Abrupt Val

-- Resolve and reject close over the same cell. A thenable job creates
-- a new pair for the same promise while the original pair stays locked.
structure Resolver where
  promise : Ref
  cell : Nat
  deriving DecidableEq

inductive Reaction where
  | resume (tag : Nat)
  | adopt (pair : Resolver)
  | handlers (pair : Resolver) (ok err : Option Ref)

inductive Status where
  | pending (waiters : List Reaction)
  | fulfilled (value : Val)
  | rejected (reason : Abrupt)

def Status.settled : Outcome → Status
  | .ok v => .fulfilled v
  | .error e => .rejected e

inductive Job where
  | reaction (r : Reaction) (out : Outcome)
  | thenable (target receiver fn : Ref)

inductive PromiseEvent where
  | object (event : Objects.Event)
  | getThen (receiver : Ref)
  | callThen (receiver fn : Ref) (pair : Resolver)
  | handler (fn : Ref) (arg : Outcome)
  | settle (promise : Ref) (out : Outcome)

structure State where
  heap : Heap := fun _ => {}
  promises : Ref → Option Status := fun _ => none
  cells : Nat → Option (Ref × Bool) := fun _ => none
  next : Nat := 0
  jobs : List Job := []
  events : List PromiseEvent := []

-- A callback has access to the newly created resolving functions.
-- It may invoke either repeatedly, perform synchronous object calls,
-- or throw. A normal return value from then is ignored. The finite
-- command list models a terminating synchronous body. A thrown callback
-- rejects through the same pair, preserving any earlier resolution.
inductive Command where
  | resolve (value : Val)
  | reject (reason : Abrupt)
  | effect (fn : Ref) (receiver : Val) (args : List Val)
  | raise (reason : Abrupt)

structure Host where
  hooks : Hooks := fun _ _ _ => unsupported
  fuel : Nat := 64
  promiseThen : Ref := 0
  callable : Ref → Bool := fun _ => false
  thenBody : Ref → Ref → Resolver → Heap → Option (List Command) := fun _ _ _ _ => none
  handler : Ref → Outcome → Action Val := fun _ _ => unsupported

def State.putStatus (s : State) (p : Ref) (status : Status) : State :=
  { s with promises := fun q => if q = p then some status else s.promises q }

def State.mark (s : State) (pair : Resolver) (used : Bool) : State :=
  { s with cells := fun k => if k = pair.cell then some (pair.promise, used) else s.cells k }

def State.record (s : State) (event : PromiseEvent) : State :=
  { s with events := s.events ++ [event] }

def State.objects (s : State) (out : Finish α) : State :=
  { s with heap := out.heap, events := s.events ++ out.events.map PromiseEvent.object }

def issue (p : Ref) (s : State) : Option (Resolver × State) := do
  _root_.guard (s.cells s.next).isNone
  let pair : Resolver := ⟨p, s.next⟩
  some (pair, { s.mark pair false with next := s.next + 1 })

def create (p : Ref) (s : State) : Option (Resolver × State) := do
  _root_.guard (s.promises p).isNone
  issue p (s.putStatus p (.pending []))

-- A reaction denotes a matched pair of fulfill/reject handlers. Its
-- branch is determined by the settlement. No handler runs at registration.
def register (p : Ref) (r : Reaction) (s : State) : Option State :=
  match s.promises p with
  | none => none
  | some (.pending rs) => some (s.putStatus p (.pending (rs ++ [r])))
  | some (.fulfilled v) => some { s with jobs := s.jobs ++ [.reaction r (.ok v)] }
  | some (.rejected e) => some { s with jobs := s.jobs ++ [.reaction r (.error e)] }

def subscribe (p : Ref) (tag : Nat) (s : State) := register p (.resume tag) s

def settle (p : Ref) (out : Outcome) (s : State) : Option State := do
  let some (.pending rs) := s.promises p | none
  let t := (s.putStatus p (.settled out)).record (.settle p out)
  some { t with jobs := s.jobs ++ rs.map (fun r => .reaction r out) }

-- Lock the shared cell *before* inspecting the resolution. Pending and
-- unresolved are distinct when a promise follows a thenable.
def claim (pair : Resolver) (s : State) (first : State → Option State) : Option State := do
  let (owner, used) ← s.cells pair.cell
  _root_.guard (owner == pair.promise)
  if used then return s
  first (s.mark pair true)

def reject (pair : Resolver) (reason : Abrupt) (s : State) : Option State :=
  claim pair s (settle pair.promise (.error reason))

def thenKey : Key := .str [116, 104, 101, 110]

def Host.function? (host : Host) : Val → Option Ref
  | .ref f => if f == host.promiseThen || host.callable f then some f else none
  | .prim _ => none

def useThen (host : Host) (p x : Ref) (out : Outcome) (s : State) : Option State :=
  match out with
  | .error e => settle p (.error e) s
  | .ok method =>
    match host.function? method with
    | none => settle p (.ok (.ref x)) s
    | some fn => some { s with jobs := s.jobs ++ [.thenable p x fn] }

def resolveValue (host : Host) (p : Ref) (value : Val) (s : State) : Option State := do
  match value with
  | .prim _ => settle p (.ok value) s
  | .ref x =>
    if x = p then return ← settle p (.error (.error .typeError)) s
    let t := s.record (.getThen x)
    if (s.promises x).isSome then
      return ← useThen host p x (.ok (.ref host.promiseThen)) t
    let got ← ordinaryGet host.hooks host.fuel x thenKey (.ref x) s.heap
    useThen host p x got.result (t.objects got)

def resolve (host : Host) (pair : Resolver) (value : Val) (s : State) : Option State :=
  claim pair s (resolveValue host pair.promise value)

def forward (host : Host) (pair : Resolver) (out : Outcome) (s : State) : Option State :=
  match out with
  | .ok v => resolve host pair v s
  | .error e => reject pair e s

-- PromiseResolve(%Promise%, x) for await. A native promise with its
-- original constructor is returned unchanged, even if already settled.
def promiseResolve (host : Host) (fresh : Ref) (value : Val) (s : State) :
    Option (Ref × State) := do
  if let .ref p := value then
    if (s.promises p).isSome then return (p, s)
  let (pair, t) ← create fresh s
  some (fresh, ← resolve host pair value t)

def chain (host : Host) (p fresh : Ref) (onFulfilled onRejected : Val) (s : State) :
    Option State := do
  let (pair, t) ← create fresh s
  register p (.handlers pair (host.function? onFulfilled) (host.function? onRejected)) t

def runBody (host : Host) (pair : Resolver) : List Command → State → Option State
  | [], s => some s
  | .resolve v :: rest, s => resolve host pair v s >>= runBody host pair rest
  | .reject e :: rest, s => reject pair e s >>= runBody host pair rest
  | .raise e :: _, s => reject pair e s
  | .effect f self args :: rest, s => do
    let out ← call host.hooks f self args s.heap
    match out.result with
    | .ok _ => runBody host pair rest (s.objects out)
    | .error e => reject pair e (s.objects out)

-- §27.2.3.1 after validating the constructor call and callable executor.
-- The executor runs immediately with the shared pair. A thrown value
-- and a failed effect both invoke reject rather than escaping.
def construct (host : Host) (fresh : Ref) (executor : List Command) (s : State) :
    Option State := do
  let (pair, t) ← create fresh s
  runBody host pair executor t

def runThenable (host : Host) (target receiver fn : Ref) (s : State) : Option State := do
  let (pair, t) ← issue target s
  let u := t.record (.callThen receiver fn pair)
  if fn = host.promiseThen then
    if (u.promises receiver).isNone then return ← reject pair (.error .typeError) u
    return ← register receiver (.adopt pair) u
  let body ← host.thenBody fn receiver pair u.heap
  runBody host pair body u

def runHandler (host : Host) (pair : Resolver) (fn : Option Ref) (arg : Outcome)
    (s : State) : Option State := do
  let some f := fn | forward host pair arg s
  let out ← host.handler f arg s.heap
  forward host pair out.result ((s.record (.handler f arg)).objects out)

abbrev Resume := Nat × Outcome

def dispatch (host : Host) (job : Job) (s : State) : Option (State × Option Resume) := do
  match job with
  | .thenable p x f => some (← runThenable host p x f s, none)
  | .reaction (.resume tag) out => some (s, some (tag, out))
  | .reaction (.adopt pair) out => some (← forward host pair out s, none)
  | .reaction (.handlers pair ok err) out =>
    let handler := match out with
      | .ok _ => ok
      | .error _ => err
    some (← runHandler host pair handler out s, none)

def step (host : Host) (s : State) : Option (State × Option Resume) :=
  match s.jobs with
  | [] => none
  | job :: jobs => dispatch host job { s with jobs }

end ECMA.Promises
