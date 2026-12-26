import AsyncCode

/- Native Promise.resolve / Promise.reject followed by a finite sequence
   of then and catch calls, ECMA-262 (2025) §§27.2.4.6–7 and 27.2.5.
   The inherited methods, constructor and species are unchanged. Each
   handler uses closed bigint arithmetic, may throw, and returns a bigint
   on its successful paths. All links are installed synchronously. Only
   then does the host run the FIFO queue, with one dispatch per link. -/
namespace ECMA.PromiseChains
open Objects Promises
open AsyncFunctions (Arithmetic Condition)

inductive Result where
  | success (n : Int)
  | failure (n : Int)
  deriving DecidableEq

def Result.outcome : Result → Outcome
  | .success n => .ok (.big n)
  | .failure n => .error (.thrown (.big n))

def Result.argument : Result → Int
  | .success n | .failure n => n

inductive ActionCode where
  | ret (value : Arithmetic)
  | raise (reason : Arithmetic)
  | bind (name : Ident) (value : Arithmetic) (rest : ActionCode)
  | branch (test : Condition) (yes no : ActionCode)
  deriving DecidableEq

def ActionCode.eval (s : Effect.Store) : ActionCode → Result
  | .ret value => .success (value.eval s)
  | .raise reason => .failure (reason.eval s)
  | .bind name value rest => rest.eval (Effect.put s name (value.eval s))
  | .branch test yes no => if test.eval s then yes.eval s else no.eval s

structure Callback where
  param : Ident
  code : ActionCode
  deriving DecidableEq

def Callback.apply (s : Effect.Store) (arg : Int) (f : Callback) :=
  f.code.eval (Effect.put s f.param arg)

inductive Link where
  | thenCall (ok err : Option Callback)
  | catchCall (err : Option Callback)
  deriving DecidableEq

def Link.ok : Link → Option Callback
  | .thenCall f _ => f
  | .catchCall _ => none

def Link.err : Link → Option Callback
  | .thenCall _ f | .catchCall f => f

def Link.eval (s : Effect.Store) (input : Result) (link : Link) : Result :=
  let handler := match input with
    | .success _ => link.ok
    | .failure _ => link.err
  match handler with
  | none => input
  | some f => f.apply s input.argument

def evaluate (s : Effect.Store) : Result → List Link → Result
  | input, [] => input
  | input, link :: tail => evaluate s (link.eval s input) tail

-- Each link has disjoint references for its receiver promise and both
-- possible handlers. The default intrinsic Promise.prototype.then is 0.
def promise (i : Nat) : Ref := 3*i + 1
def onFulfilled (i : Nat) : Ref := 3*i + 2
def onRejected (i : Nat) : Ref := 3*i + 3
def resolver (i : Nat) : Resolver := ⟨promise i, i⟩

def method (f : Ref) (handler : Option Callback) : Val :=
  if handler.isSome then .ref f else .undef

def callback (links : List Link) (fn : Ref) : Option Callback := do
  let i := (fn - 2) / 3
  let link ← links[i]?
  if fn == onFulfilled i then return ← link.ok
  if fn == onRejected i then return ← link.err
  none

def invoke (s : Effect.Store) (links : List Link) (fn : Ref) (arg : Outcome) : Action Val :=
  fun heap => do
    let f ← callback links fn
    let n ← match arg with
      | .ok (.prim (.big n)) | .error (.thrown (.prim (.big n))) => some n
      | _ => none
    return ⟨heap, (f.apply s n).outcome, []⟩

def host (s : Effect.Store) (links : List Link) : Host :=
  { callable := fun fn => fn > 0 && fn % 3 != 1, handler := invoke s links }

def install (h : Host) : Nat → List Link → Promises.State → Option Promises.State
  | _, [], world => some world
  | i, link :: tail, world => do
    let world ← chain h (promise i) (promise (i+1))
      (method (onFulfilled i) link.ok) (method (onRejected i) link.err) world
    install h (i+1) tail world

def seed (h : Host) : Result → Option Promises.State
  | .success n => (promiseResolve h (promise 0) (.big n) {}).map Prod.snd
  | .failure n => do
    let (pair, world) ← create (promise 0) {}
    reject pair (.thrown (.big n)) world

def start (s : Effect.Store) (input : Result) (links : List Link) : Option Promises.State := do
  let h := host s links
  let initial ← seed h input
  install h 0 links initial

def advance (h : Host) : Nat → Promises.State → Option Promises.State
  | 0, world => some world
  | n+1, world => do
    let (world, none) ← Promises.step h world | none
    advance h n world

def run (s : Effect.Store) (input : Result) (links : List Link) : Option Promises.State :=
  start s input links >>= advance (host s links) links.length

end ECMA.PromiseChains
