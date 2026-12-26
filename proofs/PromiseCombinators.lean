import Promise
import ObjectDense

/- ECMA-262 (2025), §§27.2.4.1–3, 27.2.4.5. The iterator supplies a
   finite sequence of values and terminates normally with no additional
   effects. Native PromiseResolve and then are intact. Registration is
   synchronous, so no native reaction can run before the final iterator
   step. This permits allocating all result slots at once.

   Each invocation reserves fresh references and continuation tags.
   Callers keep the arena disjoint from other live references (including
   callback allocations) and keep its private resolving functions private.
   Output arrays model dense own descriptors and length at creation. The
   prototype references can be supplied by the realm. Exotic array updates
   and AggregateError stack formatting are outside this module. -/
namespace ECMA.Promises.Combinators
open Objects

inductive Kind where
  | all | allSettled | any | race
  deriving DecidableEq

structure Arena where
  target : Ref
  firstTag : Nat
  arrayProto : Option Ref := none
  objectProto : Option Ref := none
  aggregateProto : Option Ref := none
  -- Primitive thrown values and ordinary references are carried directly.
  -- An abstract built-in error needs a concrete identity from the caller
  -- to store it as a property, preserving aliases for repeated inputs.
  errorAt : Nat → Error → Option Ref := fun _ _ => none

def Arena.array (a : Arena) := a.target + 1
def Arena.aggregate (a : Arena) := a.target + 2
def Arena.wrapper (a : Arena) (i : Nat) := a.target + 3 + 2*i
def Arena.snapshot (a : Arena) (i : Nat) := a.target + 4 + 2*i

structure Frame where
  kind : Kind
  arena : Arena
  pair : Resolver
  -- None is a private empty slot. A fulfilled undefined is a real value.
  slots : List (Option Outcome)

structure Session where
  frame : Frame
  state : State

inductive Delivery where
  | single (result : Outcome)
  | values (items : List Val)
  | snapshots (items : List Outcome)
  | aggregate (reasons : List Abrupt)

-- PerformPromiseAll passes the target reject function directly.
-- PerformPromiseAny does so for resolve, and race does so for both.
def immediate : Kind → Outcome → Bool
  | .race, _ | .all, .error _ | .any, .ok _ => true
  | _, _ => false

def fulfilled : Option Outcome → Option Val
  | some (.ok v) => some v
  | _ => none

def rejected : Option Outcome → Option Abrupt
  | some (.error e) => some e
  | _ => none

-- A traversal succeeds exactly when all required slots have been filled.
-- It produces the slots in index order, regardless of callback order.
def collect (slots : List (Option Outcome)) : Kind → Option Delivery
  | .all => (slots.mapM fulfilled).map .values
  | .allSettled => (slots.mapM id).map .snapshots
  | .any => (slots.mapM rejected).map .aggregate
  | .race => none

-- The slot itself witnesses AlreadyCalled. In allSettled the success
-- and failure functions share the same slot.
def Frame.react (f : Frame) (i : Nat) (out : Outcome) : Frame × Option Delivery :=
  if immediate f.kind out then (f, some (.single out))
  else
    match f.slots[i]? with
    | some none =>
      let slots := f.slots.set i (some out)
      ({f with slots}, collect slots f.kind)
    | _ => (f, none)

def lengthKey : Key := Dense.lengthKey
def statusKey : Key := .str [115,116,97,116,117,115]
def valueKey : Key := .str [118,97,108,117,101]
def reasonKey : Key := .str [114,101,97,115,111,110]
def errorsKey : Key := .str [101,114,114,111,114,115]
def fulfilledText : Val := .prim (.str [102,117,108,102,105,108,108,101,100])
def rejectedText : Val := .prim (.str [114,101,106,101,99,116,101,100])

def data (value : Val) : Descriptor := Dense.data value

def arrayObject (a : Arena) (items : List Val) : Obj :=
  Dense.arrayObject a.arrayProto items

def reasonValue (a : Arena) (i : Nat) : Abrupt → Option Val
  | .thrown v => some v
  | .error err => (a.errorAt i err).map .ref

def snapshotObject (a : Arena) (i : Nat) : Outcome → Option Obj
  | .ok v => some {proto := a.objectProto, props :=
      [(statusKey, data fulfilledText), (valueKey, data v)]}
  | .error err => do
    let v ← reasonValue a i err
    some {proto := a.objectProto, props :=
      [(statusKey, data rejectedText), (reasonKey, data v)]}

def aggregateObject (a : Arena) : Obj :=
  { proto := a.aggregateProto
    props := [(errorsKey, {kind := .data (.ref a.array) true, enumerable := false})] }

-- Snapshot objects have no observable effects before the result array
-- is published. Their references are reserved by index at registration.
def render (a : Arena) (heap : Heap) : Delivery → Option (Outcome × Heap)
  | .single out => some (out, heap)
  | .values items => some (.ok (.ref a.array), put heap a.array (arrayObject a items))
  | .snapshots items => do
    let objects ← items.zipIdx.mapM fun (out, i) => snapshotObject a i out
    let heap := objects.zipIdx.foldl (fun h (o, i) => put h (a.snapshot i) o) heap
    let values := (List.range items.length).map fun i => Val.ref (a.snapshot i)
    some (.ok (.ref a.array), put heap a.array (arrayObject a values))
  | .aggregate reasons => do
    let values ← reasons.zipIdx.mapM fun (e, i) => reasonValue a i e
    let heap := put heap a.array (arrayObject a values)
    some (.error (.thrown (.ref a.aggregate)), put heap a.aggregate (aggregateObject a))

def publish (host : Host) (f : Frame) (s : State) : Option Delivery → Option State
  | none => some s
  | some result => do
    if s.cells f.pair.cell == some (f.pair.promise, true) then return s
    let (out, heap) ← render f.arena s.heap result
    forward host f.pair out {s with heap}

-- Process inputs left to right, calling PromiseResolve even for plain
-- values. Repeated occurrences of a native promise receive distinct tags.
def install (host : Host) (a : Arena) : Nat → List Val → State → Option State
  | _, [], s => some s
  | i, value :: values, s => do
    let (p, s) ← promiseResolve host (a.wrapper i) value s
    let s ← subscribe p (a.firstTag + i) s
    install host a (i+1) values s

def start (host : Host) (kind : Kind) (a : Arena) (inputs : List Val) (s : State) :
    Option Session := do
  _root_.guard (kind == .race || inputs.length ≤ 4294967295)
  let (pair, s) ← create a.target s
  let f : Frame := ⟨kind, a, pair, List.replicate inputs.length none⟩
  let s ← install host a 0 inputs s
  return ⟨f, ← publish host f s (collect f.slots kind)⟩

def notify (host : Host) (i : Nat) (out : Outcome) (run : Session) : Option Session := do
  _root_.guard (i < run.frame.slots.length)
  let (frame, result) := run.frame.react i out
  return ⟨frame, ← publish host frame run.state result⟩

-- A tag outside this frame belongs to another combinator or an await.
-- The caller routes the returned continuation before the next job.
def route (host : Host) (run : Session) (resume : Option Resume) :
    Option (Session × Option Resume) := do
  let some (tag, out) := resume | return (run, none)
  let base := run.frame.arena.firstTag
  if base ≤ tag ∧ tag < base + run.frame.slots.length then
    return (← notify host (tag - base) out run, none)
  return (run, resume)

def turn (host : Host) (run : Session) : Option (Session × Option Resume) := do
  let (s, resume) ← step host run.state
  route host {run with state := s} resume

end ECMA.Promises.Combinators
