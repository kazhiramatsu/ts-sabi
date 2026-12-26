import AsyncUsing

/- Resource 4 has method 5. References 2 and 6 are reserved for the
   SuppressedError prototype and a fresh wrapper. Iterator symbols 2/3
   are distinct from disposal symbols 0/1. The lexical cell, iterator,
   result objects and promise references use the AsyncIteration layout. -/
namespace ECMA.AsyncUsing.Model
open Objects
open AsyncFunctions (Body)
open ForAwait (Config Visit)
open GeneratorDelegate (nextKey returnKey)
open AsyncIteration (Decision Reply input locals catching)
open AsyncIteration.Model (logKey cell log write read property method host observe Report)

def base (p : Program) (x : Int) : Heap
  | 10 => {props := [(.sym 3,property 20)]}
  | 11 => {props := [(nextKey,property 21),(returnKey,property 22)]}
  | 12 => ForAwait.Adapter.result (.ref (Resources.receiver 0)) false
  | 13 => match p.closing with
    | .done e => ForAwait.Adapter.result (.big (e.eval (p.seed x))) true
    | .reject _ => {}
  | 16 => cell (p.initial.eval (input x))
  | _ => {}

def heap (p : Program) (x : Int) :=
  (Resources.Literal.object p.kind p.resource).layout 0 (base p x)

def initial (p : Program) (x : Int) : AsyncFunctions.State :=
  {world := {heap := heap p x},fresh := 100}

def hooks (p : Program) (x : Int) (item closing : Val) : Hooks
  | 20,.ref 10,[] => method x p.acquireWrite (.ref 11)
  | 21,.ref 11,[] => method x p.nextWrite item
  | 22,.ref 11,[] => method x p.closeWrite closing
  | _,_,_ => unsupported

def config (p : Program) (x : Int) (item closing : Val) : Config :=
  {host := {hooks := hooks p x item closing, callable := fun f => 20 ≤ f && f ≤ 22}
   wrapper := (50 + ·),syncSymbol := 2,asyncSymbol := 3}

def closePromise (p : Program) (x : Int) : Body :=
  match p.closing with
  | .done _ => .ret (.ref 13)
  | .reject e => .raise (.thrown (.big (e.eval (p.seed x))))

def lookup : Proxy.Dispatch :=
  Proxy.ordinary (fun _ _ _ => unsupported) (fun f => f == Resources.method 0) 1

def acquire (p : Program) (value : Val) : Action Val := do
  let hint := if p.kind == .sync then Resources.Hint.sync else .async
  let [.resource b] ← Resources.acquire Resources.symbols lookup (fun _ => p.resource) hint value []
    | unsupported
  if b.kind == p.kind then ret (.ref b.method) else unsupported

def disposeHooks (p : Program) (x : Int) : Hooks
  | 5,.ref 4,[] => fun h => do
    let (after,result) := p.resource.call x (← log h)
    return ⟨put h 16 (cell after),result,[.define 16 logKey (.big after)]⟩
  | _,_,_ => unsupported

-- A successful synchronous fallback returns undefined. A synchronous
-- throw becomes a rejection of its wrapper. An async method here has
-- no internal awaits and rejects its own promise when it throws.
def dispose (p : Program) (x : Int) (value fn : Val) : Body :=
  match fn with
  | .ref f =>
    let effect := Body.perform (call (disposeHooks p x) f value []) Body.ret
    if p.kind == .sync then effect
    else .spawn effect fun promise => .awaiting promise .ret
  | _ => .perform unsupported .ret

def materialize (reason : Resources.Reason) : Action Val := fun h =>
  let (t,e) := reason.materialize Resources.engineError Resources.objectPrototype 6 h
  some ⟨t,.ok e,[]⟩

def afterDispose (d : Decision) (out : Generators.Exit) : Visit Unit :=
  let saved := match out with
    | .raised e => Resources.fail (prior d) e
    | _ => prior d
  match saved with
  | .ok result => AsyncIteration.Model.transfer result
  | .error reason =>
    .bindValue (materialize reason) fun e => .raised (.thrown e)

def visit (p : Program) (x : Int) (_ : Unit) (value : Val) : Visit Unit :=
  .bindValue (acquire p value) fun fn =>
  .bindValue (write fun n => p.bodyWrite.eval (locals x n)) fun
    | .prim (.big n) =>
      .statement (dispose p x value fn) (afterDispose (p.transfer.eval (locals x n)))
    | _ => .statement (.perform unsupported .ret) (fun _ => .leave ())

def result (r : Reply) : Body :=
  if r.rejected then .raise (.thrown (.big r.value)) else .ret (.big r.value)

def catchObject (p : Program) (x : Int) (value : Val) : Action Val := fun h => do
  let obj ← Resources.instanceRef h value
  let .prim (.big a) ← Resources.readField h obj Resources.errorKey | none
  let .prim (.big b) ← Resources.readField h obj Resources.suppressedKey | none
  let n ← log h
  return ⟨h,.ok (.big (p.both.body.eval (combined x n a b))),[]⟩

def handler (p : Program) (x : Int) : Abrupt → Body
  | .thrown (.prim (.big e)) => .perform AsyncIteration.Model.read fun
    | .prim (.big n) => result (p.single.eval (catching x n e))
    | _ => .perform unsupported .ret
  | .thrown (.ref obj) => .perform (catchObject p x (.ref obj)) fun
    | .prim (.big n) => result ⟨p.both.rethrow,n⟩
    | _ => .perform unsupported .ret
  | other => .raise other

def fallback (p : Program) (x : Int) : Body :=
  .perform AsyncIteration.Model.read fun
    | .prim (.big n) => .ret (.big (p.fallback.eval (locals x n)))
    | _ => .perform unsupported .ret

def body (p : Program) (x : Int) : Body :=
  .spawn (.ret (.ref 12)) fun item =>
  .spawn (closePromise p x) fun closing =>
    let cfg := config p x item closing
    let loop := ForAwait.forAwait cfg 10 1 () (visit p x) (fun _ => .done)
    (loop.tryCatch (handler p x)).followedBy (fallback p x)

def execute (p : Program) (x : Int) (turns : Nat) :=
  AsyncFunctions.run host (body p x) turns (initial p x)

def opening (p : Program) (x : Int) : List Objects.Event :=
  [.call 20 (.ref 10) [],.define 16 logKey (.big (p.acquired x)),
   .call 21 (.ref 11) [],.define 16 logKey (.big (p.pulled x))]

def disposalEvents (p : Program) (x : Int) : List Objects.Event :=
  opening p x ++ [.define 16 logKey (.big (p.visited x)),
    .call (Resources.method 0) (.ref (Resources.receiver 0)) [],
    .define 16 logKey (.big (p.disposed x))]

def events (p : Program) (x : Int) : List Objects.Event :=
  disposalEvents p x ++ [.call 22 (.ref 11) [],.define 16 logKey (.big (p.closed x))]

def finished (p : Program) (x : Int) (r : Reply) : Report :=
  ⟨some r.status,some (p.closed x),events p x,p.turns,[]⟩

def completed (p : Program) (x : Int) := (execute p x p.turns).map AsyncIteration.Model.observe

theorem acquired (p : Program) (x : Int) :
    acquire p (.ref 4) (heap p x) = some ⟨heap p x,.ok (.ref 5),[]⟩ := by
  rcases p with ⟨_,kind,_,_,_,_,_,_,_,_,_,_⟩
  cases kind <;> rfl'

theorem suppressed (h : Heap) (a b : Int) :
    let reason := Resources.Reason.suppressed (error a) (.single (error b))
    let obj := Resources.suppressedObject Resources.objectPrototype (.big a) (.big b)
    materialize reason h = some ⟨put h 6 obj,.ok (.ref 6),[]⟩ ∧
    Resources.instanceRef (put h 6 obj) (.ref 6) = some 6 ∧
    Resources.readField (put h 6 obj) 6 Resources.errorKey = some (.big a) ∧
    Resources.readField (put h 6 obj) 6 Resources.suppressedKey = some (.big b) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 21000
set_option maxHeartbeats 2500000


theorem total (p : Program) (x : Int) :
    completed p x = some (finished p x (p.reply x)) := by
  rcases p with ⟨_,kind,⟨_,fault⟩,closing,_,_,_,_,transfer,⟨both,_⟩,⟨one,_⟩,_⟩
  cases fault with
  | none => cases kind <;> cases closing <;> cases transfer <;> cases one <;> rfl'
  | some =>
    cases transfer with
    | leave | ret => cases kind <;> cases closing <;> cases one <;> rfl'
    | raise => cases kind <;> cases closing <;> cases both <;> rfl'

theorem execution (p : Program) (x : Int) :
    ∃ target t seen, execute p x p.turns = some (target,t) ∧
      AsyncIteration.Model.observe (target,t) = finished p x (p.reply x) ∧ seen.length = p.turns ∧
      Promises.QueueTrace host (initial p x).world seen t.world := by
  obtain ⟨⟨target,t⟩,ran,exactResult⟩ := Option.map_eq_some_iff.mp (total p x)
  obtain ⟨seen,size,trace⟩ := AsyncFunctions.run_trace ran
  exact ⟨target,t,seen,ran,exactResult,size,trace⟩

def nextState (p : Program) (x : Int) : Report :=
  ⟨some (.pending []),some (p.pulled x),opening p x,1,[.reaction (.resume 0) (.ok (.ref 12))]⟩

def disposeState (p : Program) (x : Int) : Report :=
  ⟨some (.pending []),some (p.disposed x),disposalEvents p x,2,
   [.reaction (.resume 1) (Resources.resumed ((p.reason x).map error))]⟩

def closing (p : Program) (x : Int) : Promises.Outcome :=
  match p.closing with
  | .done _ => .ok (.ref 13)
  | .reject e => .error (error (e.eval (p.seed x)))

def closeState (p : Program) (x : Int) : Report :=
  ⟨some (.pending []),some (p.closed x),events p x,p.turns,
   [.reaction (.resume (p.turns-1)) (closing p x)]⟩

theorem before_next (p : Program) (x : Int) :
    (execute p x 0).map AsyncIteration.Model.observe = some (nextState p x) := by
  rcases p with ⟨_,kind,_,close,_,_,_,_,_,_,_,_⟩
  cases kind <;> cases close <;> rfl'

theorem before_disposal_delivery (p : Program) (x : Int) (async : p.kind ≠ .sync) :
    (execute p x 1).map AsyncIteration.Model.observe = some (disposeState p x) := by
  rcases p with ⟨_,kind,⟨_,fault⟩,close,_,_,_,_,_,_,_,_⟩
  cases kind with
  | sync => exact (async rfl).elim
  | async | fallback => cases close <;> cases fault <;> rfl'

theorem before_close_delivery (p : Program) (x : Int) :
    (execute p x (p.turns-1)).map AsyncIteration.Model.observe = some (closeState p x) := by
  rcases p with ⟨_,kind,⟨_,fault⟩,close,_,_,_,_,transfer,_,_,_⟩
  cases kind <;> cases close <;> cases fault <;> cases transfer <;> rfl'

theorem ordered (p : Program) (x : Int) :
    (execute p x 0).map AsyncIteration.Model.observe = some (nextState p x) ∧
    (p.kind ≠ .sync → (execute p x 1).map AsyncIteration.Model.observe = some (disposeState p x)) ∧
    (execute p x (p.turns-1)).map AsyncIteration.Model.observe = some (closeState p x) ∧
    completed p x = some (finished p x (p.reply x)) :=
  ⟨before_next p x,before_disposal_delivery p x,before_close_delivery p x,total p x⟩

end ECMA.AsyncUsing.Model
