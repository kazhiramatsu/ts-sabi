import Generator
import ObjectOrdinary

/- ECMA-262 (2025), §§7.4.2–4, 7.4.7–8, 7.4.11 and 15.5.5, sync.
   The iterable, iterator and result objects use ordinary [[Get]].
   The host identifies %Symbol.iterator% and callable references. Its
   callbacks may mutate the heap or throw. An unavailable callback or
   exhausted prototype lookup has no transition. Boxing of primitives,
   proxy dispatch and async delegation are outside these rules. -/
namespace ECMA.GeneratorDelegate
open Objects
open Generators (Request IteratorResult Exit)

structure Host where
  hooks : Hooks := fun _ _ _ => unsupported
  callable : Ref → Bool := fun _ => false
  iteratorSymbol : Nat := 0
  fuel : Nat := 64

def nextKey : Key := .str [110,101,120,116]
def returnKey : Key := .str [114,101,116,117,114,110]
def throwKey : Key := .str [116,104,114,111,119]
def doneKey : Key := .str [100,111,110,101]
def valueKey : Key := .str [118,97,108,117,101]

-- An active iterator record. The next method is read once. Return and
-- throw are looked up anew at the corresponding suspension point.
structure Cursor where
  iterator : Ref
  nextMethod : Val

def get (host : Host) (target : Ref) (key : Key) : Action Val :=
  ordinaryGet host.hooks host.fuel target key (.ref target)

def getMethod (host : Host) (target : Ref) (key : Key) : Action (Option Ref) := do
  match ← get host target key with
  | .prim .undef | .prim .null => ret none
  | .ref fn => if host.callable fn then ret (some fn) else typeError
  | _ => typeError

def getIterator (host : Host) (source : Ref) : Action Cursor := do
  let some method ← getMethod host source (.sym host.iteratorSymbol) | typeError
  let .ref x ← call host.hooks method (.ref source) [] | typeError
  let next ← get host x nextKey
  ret ⟨x,next⟩

def closeAttempt (host : Host) (c : Cursor) : Action Unit := do
  let some method ← getMethod host c.iterator returnKey | ret ()
  let .ref _ ← call host.hooks method (.ref c.iterator) [] | typeError
  ret ()

-- The caller can supply a normal value or a return completion as the
-- payload. An existing throw wins over a closing failure. In both cases
-- the getter and return call retain their heap and event effects.
def iteratorClose (host : Host) (c : Cursor) (prior : Except Abrupt α) : Action α := fun h => do
  let closed ← closeAttempt host c h
  let result := match prior, closed.result with
    | .error e, _ => .error e
    | .ok _, .error e => .error e
    | .ok v, .ok _ => .ok v
  some ⟨closed.heap,result,closed.events⟩

inductive Branch where
  | suspended (cursor : Cursor) (result : Ref)
  | value (v : Val)
  | returned (v : Val)

-- A false done forwards the exact object. Accessing its value here
-- would call a getter too soon and could turn a yield into a throw.
def inspect (host : Host) (c : Cursor) (returning : Bool) (result : Val) : Action Branch := do
  let .ref obj := result | typeError
  let done ← get host obj doneKey
  if !done.truth then return .suspended c obj
  let value ← get host obj valueKey
  if returning then ret (.returned value) else ret (.value value)

def invoke (host : Host) (c : Cursor) (method : Ref) (arg : Val) (returning : Bool) :
    Action Branch := do
  let result ← call host.hooks method (.ref c.iterator) [arg]
  inspect host c returning result

def forward (host : Host) (c : Cursor) : Request → Action Branch
  | .next v => do
    let .ref f := c.nextMethod | typeError
    if host.callable f then invoke host c f v false else typeError
  | .throw err => do
    let some f ← getMethod host c.iterator throwKey | do
      let _ ← iteratorClose host c (.ok ())
      typeError
    invoke host c f err false
  | .return v => do
    let some f ← getMethod host c.iterator returnKey | ret (.returned v)
    invoke host c f v true

def beginStar (host : Host) (source : Ref) : Action Branch := do
  let cursor ← getIterator host source
  forward host cursor (.next .undef)

inductive Completion where
  | normal (value : Val)
  | returned (value : Val)
  | raised (err : Abrupt)

-- Ordinary generator code alternates with arbitrary iterable objects.
-- The continuation receives the completion of the whole yield* expression.
inductive Body where
  | finish (exit : Exit)
  | plain (body : Generators.Body) (next : Exit → Body)
  | delegate (source : Ref) (next : Completion → Body)

namespace Body

def lift (b : Generators.Body) : Body := .plain b .finish

def finishStar (k : Val → Body) : Completion → Body
  | .normal v => k v
  | .returned v => .finish (.returned v)
  | .raised e => .finish (.raised e)

def yieldStar (source : Ref) (k : Val → Body) : Body := .delegate source (finishStar k)

def bindExit (body : Body) (k : Exit → Body) : Body :=
  match body with
  | .finish e => k e
  | .plain b next => .plain b fun e => (next e).bindExit k
  | .delegate source next => .delegate source fun e => (next e).bindExit k

def tryCatch (body : Body) (k : Abrupt → Body) : Body := body.bindExit fun
  | .raised e => k e
  | e => .finish e

def tryFinally (body cleanup : Body) : Body :=
  body.bindExit fun saved => cleanup.bindExit fun final => .finish (Generators.combine saved final)

end Body

inductive State where
  | suspendedStart (body : Body)
  | suspendedYield (next : Request → Body)
  | delegating (cursor : Cursor) (next : Completion → Body)
  | executing
  | completed

inductive Result where
  | ordinary (result : IteratorResult)
  | shared (object : Ref)

abbrev Reply := Except Abrupt Result

structure Step where
  state : State
  heap : Objects.Heap
  result : Reply
  events : List Objects.Event := []

inductive Signal where
  | exited (exit : Exit)
  | yielded (value : Val) (next : Request → Body)
  | delegated (cursor : Cursor) (object : Ref) (next : Completion → Body)

structure Segment where
  signal : Signal
  heap : Objects.Heap
  events : List Objects.Event := []

def Segment.prepend (xs : List Objects.Event) (s : Segment) : Segment :=
  {s with events := xs ++ s.events}

def Segment.step (s : Segment) : Step :=
  match s.signal with
  | .exited e => ⟨.completed, s.heap, e.reply.map .ordinary, s.events⟩
  | .yielded v k => ⟨.suspendedYield k, s.heap, .ok (.ordinary ⟨v,false⟩), s.events⟩
  | .delegated c x k => ⟨.delegating c k, s.heap, .ok (.shared x), s.events⟩

def proceed (out : Finish Branch) (k : Completion → Body)
    (evaluate : Completion → Objects.Heap → Option Segment) : Option Segment :=
  match out.result with
  | .ok (.suspended c x) => some ⟨.delegated c x k, out.heap, out.events⟩
  | .ok (.value v) => (evaluate (.normal v) out.heap).map (Segment.prepend out.events)
  | .ok (.returned v) => (evaluate (.returned v) out.heap).map (Segment.prepend out.events)
  | .error e => (evaluate (.raised e) out.heap).map (Segment.prepend out.events)

def advance (host : Host) (body : Body) (h : Objects.Heap) : Option Segment :=
  match body with
  | .finish e => some ⟨.exited e, h, []⟩
  | .plain b k => do
    let segment ← Generators.advance b h
    match segment.boundary with
    | .exited e => (advance host (k e) segment.heap).map (Segment.prepend segment.events)
    | .yielded v next =>
      some ⟨.yielded v (fun q => .plain (next q) k), segment.heap, segment.events⟩
  | .delegate source k => do
    let out ← beginStar host source h
    proceed out k fun e => advance host (k e)

def resume (host : Host) (phase : State) (q : Request) (h : Objects.Heap) : Option Step :=
  match phase, q with
  | .executing, _ => some ⟨.executing, h, .error (.error .typeError), []⟩
  | .suspendedStart b, .next _ => (advance host b h).map Segment.step
  | .suspendedStart _, other | .completed, other =>
    some ⟨.completed, h, (Generators.closed other).map .ordinary, []⟩
  | .suspendedYield k, req => (advance host (k req) h).map Segment.step
  | .delegating c k, req => do
    let out ← forward host c req h
    (proceed out k fun e => advance host (k e)).map Segment.step

structure Batch where
  state : State
  heap : Objects.Heap
  replies : List Reply
  events : List Objects.Event

def drive (host : Host) (phase : State) (h : Objects.Heap) : List Request → Option Batch
  | [] => some ⟨phase,h,[],[]⟩
  | q :: qs => do
    let head ← resume host phase q h
    let rest ← drive host head.state head.heap qs
    some ⟨rest.state,rest.heap,head.result :: rest.replies,head.events ++ rest.events⟩

end ECMA.GeneratorDelegate
