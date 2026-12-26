import AsyncFunction
import GeneratorDelegate

/- ECMA-262 (2025) §§7.4.4, 7.4.13, 14.7.5.7 and 27.1.6.
   Ordinary iterable, iterator and result objects. A native async iterator
   returns an awaitable next result. The sync adapter separately awaits
   the value, including when done is true. The adapter's result objects
   have ordinary data properties and no inherited then method. The host
   supplies distinct well-known symbols and reserves wrapper 0 for close
   and wrapper i for the pull with i remaining, disjoint from live and
   future objects, callbacks and promise references.

   State passed to a visit represents lexical bindings. A visit may run
   async statements, mutate objects, suspend, break, return or throw.
   The pull count bounds finite observations. Using up that count before
   completion produces no transition. Only explicit abrupt completions
   throw JavaScript exceptions. No labels or primitive-source boxing. -/
namespace ECMA.ForAwait
open Objects
open AsyncFunctions (Body)
open Generators (Exit)
open GeneratorDelegate (Cursor nextKey returnKey valueKey doneKey)

structure Config where
  host : Promises.Host
  wrapper : Nat → Ref
  asyncSymbol : Nat := 1
  syncSymbol : Nat := 0

def Config.protocol (cfg : Config) : GeneratorDelegate.Host :=
  {hooks := cfg.host.hooks, callable := cfg.host.callable, iteratorSymbol := cfg.syncSymbol,
    fuel := cfg.host.fuel}

structure Record where
  cursor : Cursor
  adapted : Bool

-- Use the same GetMethod, receiver and accessor semantics as yield*.
def lookup (cfg : Config) (x : Ref) (k : Key) : Action Val := do
  match ← GeneratorDelegate.getMethod cfg.protocol x k with
  | none => ret .undef
  | some f => ret (.ref f)

def get (cfg : Config) (x : Ref) (k : Key) := GeneratorDelegate.get cfg.protocol x k
def invoke (cfg : Config) (x f : Ref) := call cfg.host.hooks f (.ref x) []

def acquire (cfg : Config) (source : Ref) (adapted : Bool) (k : Record → Body) : Val → Body
  | .prim _ => .raise (.error .typeError)
  | .ref method => .perform (invoke cfg source method) fun
    | .prim _ => .raise (.error .typeError)
    | .ref iterator => .perform (get cfg iterator nextKey) fun next =>
      k ⟨⟨iterator, next⟩, adapted⟩

def withIterator (cfg : Config) (source : Ref) (k : Record → Body) : Body :=
  .perform (lookup cfg source (.sym cfg.asyncSymbol)) fun
    | .prim .undef =>
      .perform (lookup cfg source (.sym cfg.syncSymbol)) (acquire cfg source true k)
    | method => acquire cfg source false k method

def callNext (cfg : Config) (c : Cursor) : Action Val :=
  match c.nextMethod with
  | .ref f => if cfg.host.callable f then invoke cfg c.iterator f else typeError
  | _ => typeError

namespace Adapter

def result (value : Val) (done : Bool) : Obj :=
  {props := [(valueKey, ⟨.data value true, true, true⟩),
             (doneKey, ⟨.data (.bool done) true, true, true⟩)]}

def box (x : Ref) (value : Val) (done : Bool) : Action Val := fun heap =>
  some ⟨put heap x (result value done), .ok (.ref x), []⟩

-- A rejection from a yielded value closes a still-open sync iterator.
-- Existing throws take priority over any failure of that sync close.
def unwrap (cfg : Config) (c : Cursor) (x : Ref) (done closeOnRejection : Bool) :
    Promises.Outcome → Body
  | .ok v => .perform (box x v done) .ret
  | .error e =>
    if !done && closeOnRejection then
      .perform (GeneratorDelegate.iteratorClose cfg.protocol c (.error e)) .ret
    else .raise e

def unpack (cfg : Config) (c : Cursor) (x : Ref) (closeOnRejection : Bool) : Val → Body
  | .prim _ => .raise (.error .typeError)
  | .ref obj => .perform (get cfg obj doneKey) fun done =>
    .perform (get cfg obj valueKey) fun value =>
      .wait value (unwrap cfg c x done.truth closeOnRejection)

-- Spawn gives the wrapper a fresh native promise. Its initial segment
-- performs the synchronous call and property reads in the caller's turn.
def pull (cfg : Config) (c : Cursor) (n : Nat) : Body :=
  .perform (callNext cfg c) (unpack cfg c (cfg.wrapper (n+1)) true)

def close (cfg : Config) (c : Cursor) : Body :=
  .perform (lookup cfg c.iterator returnKey) fun
    | .ref f => .perform (invoke cfg c.iterator f) (unpack cfg c (cfg.wrapper 0) false)
    | _ => .perform (box (cfg.wrapper 0) .undef true) .ret

end Adapter

def failedClose : Exit → Abrupt → Exit
  | .raised saved, _ => .raised saved
  | _, err => .raised err

def afterClose (saved : Exit) : Promises.Outcome → Body
  | .ok (.ref _) => .finish saved
  | .ok (.prim _) => .finish (failedClose saved (.error .typeError))
  | .error err => .finish (failedClose saved err)

-- GetMethod and Call failures have no intervening await. The result of
-- a successful call always suspends, even when a throw is being preserved.
def afterCall (saved : Exit) : Promises.Outcome → Body
  | .error err => .finish (failedClose saved err)
  | .ok value => .wait value (afterClose saved)

def nativeClose (cfg : Config) (c : Cursor) (saved : Exit) : Body :=
  .effect (lookup cfg c.iterator returnKey) fun
    | .error err => .finish (failedClose saved err)
    | .ok (.ref f) => .effect (invoke cfg c.iterator f) (afterCall saved)
    | .ok _ => .finish saved

def close (cfg : Config) (r : Record) (saved : Exit) : Body :=
  if r.adapted then .spawn (Adapter.close cfg r.cursor) fun p => .wait p (afterClose saved)
  else nativeClose cfg r.cursor saved

inductive Visit (α : Type) where
  | more (acc : α)
  | leave (acc : α)
  | returned (value : Val)
  | raised (err : Abrupt)
  | statement (body : Body) (k : Exit → Visit α)

namespace Visit

-- The assignment or binding occurs inside the close-protected part.
def bindValue (op : Action Val) (k : Val → Visit α) : Visit α :=
  .statement (.perform op .ret) fun
    | .raised err => .raised err
    | .returned v => k v
    | .normal => k .undef

def exec (cfg : Config) (r : Record) (again finish : α → Body) : Visit α → Body
  | .more state => again state
  | .leave state => (close cfg r .normal).followedBy (finish state)
  | .returned v => close cfg r (.returned v)
  | .raised e => close cfg r (.raised e)
  | .statement b k => b.bindExit fun exit => exec cfg r again finish (k exit)

end Visit

-- Abrupt completion of next, its await, done or value exits immediately.
-- Only binding and statement evaluation are protected by AsyncIteratorClose.
def inspect (cfg : Config) (finished : Body) (use : Val → Body) : Val → Body
  | .prim _ => .raise (.error .typeError)
  | .ref x => .perform (get cfg x doneKey) fun done =>
    if done.truth then finished else .perform (get cfg x valueKey) use

def pull (cfg : Config) (r : Record) (n : Nat) (k : Val → Body) : Body :=
  if r.adapted then .spawn (Adapter.pull cfg r.cursor n) fun p => .awaiting p k
  else .perform (callNext cfg r.cursor) fun value => .awaiting value k

def loop (cfg : Config) (r : Record) (visit : α → Val → Visit α) (finish : α → Body) :
    Nat → α → Body
  | 0, _ => .perform unsupported .ret
  | n+1, state =>
    let use := fun value => (visit state value).exec cfg r (loop cfg r visit finish n) finish
    pull cfg r n (inspect cfg (finish state) use)

def forAwait (cfg : Config) (source : Ref) (pulls : Nat) (initial : α)
    (visit : α → Val → Visit α) (finish : α → Body) : Body :=
  withIterator cfg source fun record => loop cfg record visit finish pulls initial

end ECMA.ForAwait
