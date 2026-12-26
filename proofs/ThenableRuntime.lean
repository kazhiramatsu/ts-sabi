import ThenableCode

/- The executor runs through the getter before doing its last write.
   A callable result schedules exactly one thenable job with a fresh
   resolving pair. The user reaction runs after that job, or directly
   after a synchronous getter throw. There are no unrelated jobs. -/
namespace ECMA.Thenables.Model
open Objects
open Promises (Host Outcome Job Resolver PromiseEvent)

def outer : Resolver := ⟨1,0⟩
def chainPair : Resolver := ⟨2,1⟩
def callbackPair : Resolver := ⟨1,2⟩

def created : Promises.State := {
  heap := initial
  promises := fun p => if p = 1 then some (.pending []) else none
  cells := fun k => if k = 0 then some (1,false) else none
  next := 1 }

theorem create : Promises.create 1 {heap := initial} = some (outer,created) := by rfl'

def trapHeap (p : Program) (x : Int) :=
  if p.proxy.isSome then put initial logCell (cell (p.before x)) else initial

def gotHeap (p : Program) (x : Int) := put (trapHeap p x) logCell (cell (p.during x))

def getResult (p : Program) (x : Int) : Outcome :=
  match p.exit with
  | .thrown _ => .error (.thrown (.big (p.value x)))
  | .callback _ _ _ => .ok (.ref callbackId)

def calls (p : Program) (x : Int) : List Objects.Event :=
  let trap := if p.proxy.isSome then
    [.call trapId (.ref handler) [.ref target,Promises.thenKey.value,.ref wrapper],
     .define logCell logKey (.big (p.before x)),.call outerReject .undef [.big x]]
    else []
  trap ++ [.call getterId (.ref (receiver p)) [],.define logCell logKey (.big (p.during x)),
    .call outerReject .undef [.big (x-1)],.call outerResolve .undef [.big (x-2)]]

def got (p : Program) (x : Int) : Finish Val :=
  ⟨gotHeap p x,getResult p x,calls p x⟩

set_option maxRecDepth 8000 in
theorem get_now (p : Program) (x : Int) (host : Host) :
    classGet p x host outer (entered created outer (receiver p)) (receiver p) initial =
      some (got p x) := by
  obtain ⟨proxy,getter,after,exit⟩ := p
  cases proxy <;> cases exit <;> rfl'

-- The effect command models the assignment to the captured log.
-- The next three commands settle, try the other function, and throw.
-- Each argument is evaluated in the updated environment.
def commands (p : Program) (x : Int) (fn self : Ref) (h : Heap) :
    Option (List Promises.Command) := do
  _root_.guard (fn == callbackId && self == receiver p)
  let .callback write fails e := p.exit | none
  let before ← log h
  let next := write.eval (locals x before)
  let n := Val.big (e.eval (locals x next))
  let first := if fails then Promises.Command.reject (.thrown n) else .resolve n
  let second := if fails then Promises.Command.resolve (.big x) else .reject (.thrown (.big x))
  return [.effect effectId (.ref self) [],first,second,.raise (.thrown (.big x))]

def host (p : Program) (x : Int) : Host := {
  callable := fun id => id == callbackId || id == narrowId
  thenBody := fun f self _ h => commands p x f self h
  hooks := fun fn self args => do
    let .callback write _ _ := p.exit | unsupported
    if fn != effectId || !self.same (.ref (receiver p)) || !args.isEmpty then unsupported
    else
      let _ ← update x write
      return .undef
  handler := fun fn outcome => do
    if fn != narrowId then unsupported
    else
      match outcome with
      | .ok (.prim (.big v)) => ret (.big v)
      | .ok _ => ret (.big 0)
      | .error _ => unsupported }

def looked (p : Program) (x : Int) :=
  (entered created outer (receiver p)).objects (got p x)

def captured (p : Program) (x : Int) : Promises.State :=
  let s := looked p x
  match p.exit with
  | .callback _ _ _ => {s with jobs := [.thenable 1 (receiver p) callbackId]}
  | .thrown _ => (s.putStatus 1 (.settled (getResult p x))).record (.settle 1 (getResult p x))

theorem captured_now (p : Program) (x : Int) :
    resolveVia (host p x) (classGet p x (host p x)) outer (receiver p) created =
      some (captured p x) := by
  have distinct : receiver p ≠ outer.promise := by unfold receiver; split <;> decide
  have foreign : created.promises (receiver p) = none := by unfold receiver; split <;> rfl
  rw [after_get _ rfl distinct foreign (get_now p x _)]
  obtain ⟨proxy,getter,after,exit⟩ := p
  cases exit <;> rfl'

theorem getter_first (p : Program) (x : Int) :
    (captured p x).cells 0 = some (1,true) ∧
    log (captured p x).heap = some (p.during x) ∧
    (captured p x).jobs = if p.exit.deferred then [.thenable 1 (receiver p) callbackId] else [] := by
  obtain ⟨proxy,getter,after,exit⟩ := p
  cases exit <;> exact ⟨rfl,by rfl',rfl⟩

def resume (p : Program) (x : Int) (pair : Resolver) (s : Promises.State) :
    Option Promises.State := do
  let out ← update x p.after s.heap
  let .ok _ := out.result | none
  Promises.reject pair (.thrown (.big x)) (s.objects out)

def execute (p : Program) (x : Int) : Option Promises.State := do
  let (pair,t) ← Promises.create 1 {heap := initial}
  let h := host p x
  let ready ← resolveVia h (classGet p x h) pair (receiver p) t
  let endOfBody ← resume p x pair ready
  Promises.chain h 1 2 (.ref narrowId) .undef endOfBody

def eventJob (p : Program) (x : Int) : Job :=
  .reaction (.handlers chainPair (some narrowId) none) (p.outcome x)

def jobs (p : Program) (x : Int) : List Job :=
  if p.exit.deferred then [.thenable 1 (receiver p) callbackId,eventJob p x] else [eventJob p x]

-- Record the jobs actually dispatched by the FIFO machine. The bound
-- is derived from the source, and the totality theorem also requires an
-- empty final queue and equality with the whole predicted sequence.
def drain (h : Host) : Nat → Promises.State → Option (List Job × Promises.State)
  | 0,s => some ([],s)
  | k+1,s => do
    let first :: _ := s.jobs | none
    let (next,none) ← Promises.step h s | none
    let (rest,t) ← drain h k next
    return (first :: rest,t)

def run (p : Program) (x : Int) : Option (List Job × Promises.State) := do
  let s ← execute p x
  drain (host p x) (jobs p x).length s

end ECMA.Thenables.Model
