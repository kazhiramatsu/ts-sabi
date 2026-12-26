import AsyncIteration
import AsyncFunctionLaws

/- Reference layout. Private result objects 12 and 13, shared lexical
   cell 16, source 10, iterator 11, intrinsic Promise.prototype.then 0.
   The local methods cannot observe allocation order or promise internals.
   For the closed literal arguments here, Promise.resolve and reject
   have the same synchronous create/forward steps as spawn of an immediate
   return or throw. This gives the actual native promises to the methods. -/
namespace ECMA.AsyncIteration.Model
open Objects
open GeneratorDelegate (nextKey returnKey)
open AsyncFunctions (Body Arithmetic)
open ForAwait (Config Visit)
open Promises (Job PromiseEvent)

def logKey : Key := .str [108,111,103]
def cell (n : Int) : Obj := {props := [(logKey,⟨.data (.big n) true,true,true⟩)]}

def log (heap : Heap) : Option Int := do
  let some ⟨.data (.prim (.big n)) _,_,_⟩ := (heap 16).own logKey | none
  return n

def write (fn : Int → Int) : Action Val := fun h => do
  let n := fn (← log h)
  return ⟨put h 16 (cell n),.ok (.big n),[.define 16 logKey (.big n)]⟩

def read : Action Val := fun h => do return ⟨h,.ok (.big (← log h)),[]⟩

def property (x : Ref) : Descriptor := ⟨.data (.ref x) true,true,true⟩

def heap (p : Program) (x : Int) : Heap
  | 10 => {props := [(.sym 1,property 20)]}
  | 11 => {props := [(nextKey,property 21),(returnKey,property 22)]}
  | 12 => match p.pull with
    | .item e => ForAwait.Adapter.result (.big (e.eval (p.seed x))) false
    | .done e => ForAwait.Adapter.result (.big (e.eval (p.seed x))) true
    | .reject _ => {}
  | 13 => match p.closing with
    | .done e => ForAwait.Adapter.result (.big (e.eval (p.seed x))) true
    | .reject _ => {}
  | 16 => cell (p.initial.eval (input x))
  | _ => {}

def method (x : Int) (e : Arithmetic) (value : Val) : Action Val := do
  let _ ← write fun n => e.eval (locals x n)
  ret value

def hooks (p : Program) (x : Int) (item closing : Val) : Hooks
  | 20,.ref 10,[] => method x p.acquireWrite (.ref 11)
  | 21,.ref 11,[] => method x p.nextWrite item
  | 22,.ref 11,[] => method x p.closeWrite closing
  | _,_,_ => unsupported

def config (p : Program) (x : Int) (item closing : Val) : Config :=
  {host := {hooks := hooks p x item closing, callable := fun f => 20 ≤ f && f ≤ 22}
   wrapper := (50 + ·)}

def host : Promises.Host := {}

def initial (p : Program) (x : Int) : AsyncFunctions.State :=
  {world := {heap := heap p x},fresh := 100}

def itemPromise (p : Program) (x : Int) : Body :=
  match p.pull with
  | .item _ | .done _ => .ret (.ref 12)
  | .reject e => .raise (.thrown (.big (e.eval (p.seed x))))

def closePromise (p : Program) (x : Int) : Body :=
  match p.closing with
  | .done _ => .ret (.ref 13)
  | .reject e => .raise (.thrown (.big (e.eval (p.seed x))))

def transfer : Decision → Visit Unit
  | .leave => .leave ()
  | .ret n => .returned (.big n)
  | .raise n => .raised (.thrown (.big n))

def visit (p : Program) (x : Int) (choose : Int → Int → Decision) (_ : Unit) :
    Val → Visit Unit
  | .prim (.big y) =>
    .bindValue (write fun n => p.bodyWrite.eval (visiting x n y)) fun
      | .prim (.big n) => transfer (choose n y)
      | _ => .statement (.perform unsupported .ret) (fun _ => .leave ())
  | _ => .statement (.perform unsupported .ret) (fun _ => .leave ())

def handler (p : Program) (x : Int) : Abrupt → Body
  | .thrown (.prim (.big e)) => .perform read fun
    | .prim (.big n) =>
      let value := p.handler.eval (catching x n e)
      if p.rethrow then .raise (.thrown (.big value)) else .ret (.big value)
    | _ => .perform unsupported .ret
  | other => .raise other

def fallback (p : Program) (x : Int) : Body :=
  .perform read fun
    | .prim (.big n) => .ret (.big (p.fallback.eval (locals x n)))
    | _ => .perform unsupported .ret

def body (p : Program) (x : Int) (choose : Int → Int → Decision) : Body :=
  .spawn (itemPromise p x) fun item =>
  .spawn (closePromise p x) fun closing =>
    let cfg := config p x item closing
    let iter := ForAwait.forAwait cfg 10 1 () (visit p x choose) (fun _ => .done)
    (iter.tryCatch (handler p x)).followedBy (fallback p x)

def execute (p : Program) (x : Int) (turns : Nat) :=
  AsyncFunctions.run host (body p x (p.choice x)) turns (initial p x)

structure Report where
  status : Option Promises.Status
  log : Option Int
  events : List Objects.Event
  ticks : Nat
  jobs : List Job

def observe (result : Ref × AsyncFunctions.State) : Report :=
  let (r,t) := result
  let events := t.world.events.filterMap fun
    | .object e => some e
    | _ => none
  ⟨t.world.promises r,log t.world.heap,events,t.nextTag,t.world.jobs⟩

def opening (p : Program) (x : Int) : List Objects.Event :=
  [.call 20 (.ref 10) [],.define 16 logKey (.big (p.acquired x)),
   .call 21 (.ref 11) [],.define 16 logKey (.big (p.pulled x))]

def events (p : Program) (x : Int) : List Objects.Event :=
  opening p x ++ match p.pull with
  | .done _ | .reject _ => []
  | .item e =>
    let y := e.eval (p.seed x)
    [.define 16 logKey (.big (p.visited x y)),.call 22 (.ref 11) [],
     .define 16 logKey (.big (p.closed x y))]

def expected (p : Program) (x : Int) : Report :=
  ⟨some (p.reply x).status,some (p.finalLog x),events p x,p.turns,[]⟩

def completed (p : Program) (x : Int) := (execute p x p.turns).map observe

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

-- Separate the resumed body just after the assignment. The input to
-- transfer is the actual item and the new value of the shared cell.
def resumeAt (p : Program) (x y : Int) (d : Decision) (r : Objects.Ref) (s : AsyncFunctions.State) :
    Option (AsyncFunctions.State × Option Promises.Resume) := do
  let (world,_) ← Promises.step host s.world
  let w ← write (fun n => p.bodyWrite.eval (visiting x n y)) world.heap
  let before := ({s with world := world.objects w}).clear 0
  let cfg := config p x (.ref 101) (.ref 102)
  let it : ForAwait.Record := ⟨⟨11,.ref 21⟩,false⟩
  let finish := fun _ : Unit => AsyncFunctions.Body.done
  let again := ForAwait.loop cfg it (visit p x (p.choice x)) finish 0
  let rest := (transfer d).exec cfg it again finish
  let after := (rest.tryCatch (handler p x)).followedBy (fallback p x)
  let t ← AsyncFunctions.runSegment host ⟨r,0⟩ after before
  return (t,none)

def reached (p : Program) (x y : Int) (d : Decision) (remaining : Nat) :
    Option (Objects.Ref × AsyncFunctions.State) := do
  let (r,s) ← AsyncFunctions.start host (body p x (p.choice x)) (initial p x)
  let next : Option AsyncFunctions.State := do
    let (t,none) ← resumeAt p x y d r s | none
    AsyncFunctions.advance host remaining t
  return (r,← next)


theorem reached_item (p : Program) (x : Int) (a : AsyncFunctions.Arithmetic)
    (item : p.pull = .item a) (n : Nat) :
    let y := a.eval (p.seed x)
    execute p x (n+1) = reached p x y (p.decided x y) n := by
  rcases p with ⟨_,pull,closing,_,_,_,_,_,_,_,_⟩
  change pull = _ at item
  subst pull
  cases closing <;> simp only [execute,reached,AsyncFunctions.run,AsyncFunctions.advance] <;> rfl'

theorem effects (p : Program) (x : Int) (a : AsyncFunctions.Arithmetic)
    (item : p.pull = .item a) (d : Decision) :
    let y := a.eval (p.seed x)
    (reached p x y d 1).map observe =
      some ⟨some (p.resolveClose x (p.closed x y) d).status,
        some (p.finalLog x),events p x,p.turns,[]⟩ := by
  rcases p with ⟨_,pull,closing,_,_,_,_,_,rethrow,_,_⟩
  change pull = _ at item
  subst pull
  cases closing <;> cases rethrow <;> cases d <;> rfl'

theorem total (p : Program) (x : Int) : completed p x = some (expected p x) := by
  cases h : p.pull with
  | item e =>
    have turns : p.turns = 2 := by simp [Program.turns,h]
    rw [completed,turns,reached_item p x e h 1,effects p x e h]
    simp [expected,Program.reply,h]
  | done e =>
    rcases p with ⟨_,pull,closing,_,_,_,_,_,_,_,_⟩
    change pull = _ at h
    subst pull
    cases closing <;> rfl'
  | reject e =>
    rcases p with ⟨_,pull,closing,_,_,_,_,_,rethrow,_,_⟩
    change pull = _ at h
    subst pull
    cases closing <;> cases rethrow <;> rfl'

theorem execution (p : Program) (x : Int) :
    ∃ target t seen, execute p x p.turns = some (target,t) ∧
      observe (target,t) = expected p x ∧ seen.length = p.turns ∧
      Promises.QueueTrace host (initial p x).world seen t.world := by
  obtain ⟨⟨target,t⟩,ran,exactResult⟩ := Option.map_eq_some_iff.mp (total p x)
  obtain ⟨seen,size,trace⟩ := AsyncFunctions.run_trace ran
  exact ⟨target,t,seen,ran,exactResult,size,trace⟩

def nextOutcome (p : Program) (x : Int) : Promises.Outcome :=
  match p.pull with
  | .item _ | .done _ => .ok (.ref 12)
  | .reject e => .error (.thrown (.big (e.eval (p.seed x))))

def closeOutcome (p : Program) (x : Int) : Promises.Outcome :=
  match p.closing with
  | .done _ => .ok (.ref 13)
  | .reject e => .error (.thrown (.big (e.eval (p.seed x))))

def waitingNext (p : Program) (x : Int) : Report :=
  ⟨some (.pending []),some (p.pulled x),opening p x,1,[.reaction (.resume 0) (nextOutcome p x)]⟩

def waitingClose (p : Program) (x : Int) : Report :=
  ⟨some (.pending []),some (p.finalLog x),events p x,2,[.reaction (.resume 1) (closeOutcome p x)]⟩

theorem before_next (p : Program) (x : Int) :
    (execute p x 0).map observe = some (waitingNext p x) := by
  rcases p with ⟨_,pull,closing,_,_,_,_,_,_,_,_⟩
  cases pull <;> cases closing <;> rfl'

theorem pending_close (p : Program) (x : Int) (a : AsyncFunctions.Arithmetic)
    (item : p.pull = .item a) (d : Decision) :
    (reached p x (a.eval (p.seed x)) d 0).map observe = some (waitingClose p x) := by
  rcases p with ⟨_,pull,closing,_,_,_,_,_,_,_,_⟩
  change pull = _ at item
  subst pull
  cases closing <;> cases d <;> rfl'

theorem before_close (p : Program) (x : Int) (a : AsyncFunctions.Arithmetic)
    (item : p.pull = .item a) :
    (execute p x 1).map observe = some (waitingClose p x) := by
  rw [reached_item p x a item 0,pending_close p x a item]

end ECMA.AsyncIteration.Model
