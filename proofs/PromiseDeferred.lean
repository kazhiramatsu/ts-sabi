import PromiseCombinatorsProperties

/- ECMA-262 2025 §§27.2.4.1–3, 27.2.4.5, 27.2.4.9. Construct two
   independent Promise.withResolvers capabilities. Install the combinator
   while both are pending in this module. PromiseDeferredEarly also
   permits registration after one or both have settled. Evaluate any
   finite sequence of synchronous resolve/reject calls before the host
   dispatches jobs. The holder
   objects are fresh and never escape. No mutations, inherited lookups,
   species changes, user thenables, external jobs or later settlement
   sources. Only primitive bigint settlements are admitted. -/
namespace ECMA.Promises.Deferred
open Objects
open Combinators (Kind Session Arena Frame data)

inductive Method where
  | allSettled | any | race | all
  deriving DecidableEq

def Method.kind : Method → Kind
  | .allSettled => .allSettled
  | .any => .any
  | .race => .race
  | .all => .all

inductive Side where
  | left | right
  deriving DecidableEq

def Side.other : Side → Side
  | .left => .right
  | .right => .left

def Side.index : Side → Nat
  | .left => 0
  | .right => 1

def Side.resolver (side : Side) : Resolver := ⟨side.index+1,side.index⟩
def Side.holder (side : Side) : Ref := 10 + side.index
def Side.resolveFn (side : Side) : Ref := 12 + side.index
def Side.rejectFn (side : Side) : Ref := 14 + side.index

inductive Reply where
  | fulfilled (x : Int)
  | rejected (e : Int)
  deriving DecidableEq

def Reply.outcome : Reply → Outcome
  | .fulfilled x => .ok (.big x)
  | .rejected e => .error (.thrown (.big e))

structure Signal where
  side : Side
  reply : Reply
  deriving DecidableEq

def promiseKey : Key := .str [112,114,111,109,105,115,101]
def resolveKey : Key := .str [114,101,115,111,108,118,101]
def rejectKey : Key := .str [114,101,106,101,99,116]

def holderObject (side : Side) (pair : Resolver) : Obj :=
  {props := [(promiseKey,data (.ref pair.promise)),(resolveKey,data (.ref side.resolveFn)),
             (rejectKey,data (.ref side.rejectFn))]}

def holderField (s : Promises.State) (side : Side) (key : Key) : Option Ref := do
  let some ⟨.data (.ref r) true,true,true⟩ := (s.heap side.holder).own key | none
  return r

def allocate (side : Side) (s : Promises.State) : Option Promises.State := do
  let (pair,t) ← create side.resolver.promise s
  _root_.guard (pair == side.resolver)
  return {t with heap := put t.heap side.holder (holderObject side pair)}

def arena : Arena := Combinators.Source.arena 2

def start (method : Method) : Option Session := do
  let s ← allocate .left {}
  let t ← allocate .right s
  let a ← holderField t .left promiseKey
  let b ← holderField t .right promiseKey
  Combinators.start {} method.kind arena [.ref a,.ref b] t

def signal (cmd : Signal) (s : Promises.State) : Option Promises.State := do
  let (key,fn) := match cmd.reply with
    | .fulfilled _ => (resolveKey,cmd.side.resolveFn)
    | .rejected _ => (rejectKey,cmd.side.rejectFn)
  let actual ← holderField s cmd.side key
  _root_.guard (actual == fn)
  forward {} cmd.side.resolver cmd.reply.outcome s

def submit : List Signal → Promises.State → Option Promises.State
  | [],s => some s
  | cmd :: tail,s => signal cmd s >>= submit tail

def registered (method : Method) (cmds : List Signal) : Option Session := do
  let run ← start method
  return {run with state := ← submit cmds run.state}

def execute (method : Method) (cmds : List Signal) (jobs : Nat) : Option Session :=
  registered method cmds >>= Combinators.Source.advance jobs

-- Remember both the first result per capability and which side went
-- first. Unsettled inputs contribute no reaction to the closed queue.
inductive History where
  | empty
  | first (side : Side) (x : Reply)
  | both (firstSide : Side) (x y : Reply)
  deriving DecidableEq

def History.add (history : History) (cmd : Signal) :=
  match history with
  | .empty => History.first cmd.side cmd.reply
  | .first side x => if cmd.side = side then history else .both side x cmd.reply
  | .both .. => history

def history (cmds : List Signal) := cmds.foldl History.add .empty

def History.count : History → Nat
  | .empty => 0
  | .first .. => 1
  | .both .. => 2

def History.take : History → Nat → History
  | _,0 | .empty,_ => .empty
  | .first s x,_+1 | .both s x _,1 => .first s x
  | .both s x y,_+2 => .both s x y

inductive Answer where
  | pending
  | winner (x : Int)
  | snapshots (left right : Reply)
  | aggregate (left right : Int)
  | rejection (reason : Int)
  | values (left right : Int)
  deriving DecidableEq

def expected : Method → History → Answer
  | .any,.first _ (.fulfilled x) | .any,.both _ (.fulfilled x) _ => .winner x
  | .any,.both _ (.rejected _) (.fulfilled y) => .winner y
  | .any,.both .left (.rejected a) (.rejected b)
  | .any,.both .right (.rejected b) (.rejected a) => .aggregate a b
  | .allSettled,.both .left a b | .allSettled,.both .right b a => .snapshots a b
  | .race,.first _ (.fulfilled x) | .race,.both _ (.fulfilled x) _ => .winner x
  | .race,.first _ (.rejected e) | .race,.both _ (.rejected e) _ => .rejection e
  | .all,.first _ (.rejected e) | .all,.both _ (.rejected e) _ => .rejection e
  | .all,.both _ (.fulfilled _) (.rejected e) => .rejection e
  | .all,.both .left (.fulfilled x) (.fulfilled y)
  | .all,.both .right (.fulfilled y) (.fulfilled x) => .values x y
  | _,_ => .pending

end ECMA.Promises.Deferred
