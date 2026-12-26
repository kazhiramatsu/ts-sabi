import DisposableStackCode

/- Execution of the closed registration list via real native promises.
   Defer calls back into the same marked handle. Synchronous stacks
   call every method immediately. An async stack awaits each returned
   promise, including the promise wrapping a synchronous fallback.
   Nullish records are absent from this source fragment. -/
namespace ECMA.DisposableStacks.Model
open Objects
open Resources (Code Hint Method)
open AsyncIteration (Reply locals catching)
open AsyncIteration.Model (cell log write read logKey host observe Report)
open AsyncFunctions (Body)

def callback (x : Int) (code : Code) : Hooks
  | 5,.ref 4,[] => fun h => do
    let (n,out) := code.call x (← log h)
    return ⟨Objects.put h 16 (cell n),out,[.define 16 logKey (.big n)]⟩
  | 7,.prim .undef,[.prim (.big v)] => fun h => do
    let n := code.write.eval (bound x (← log h) v)
    let out : Promises.Outcome := match code.fault with
      | none => .ok .undef
      | some e => .error (.thrown (.big (e.eval (bound x n v))))
    return ⟨Objects.put h 16 (cell n),out,[.define 16 logKey (.big n)]⟩
  | 8,.prim .undef,[] => ret .undef
  | _,_,_ => unsupported

def disposeCall : Action Val :=
  Objects.call (fun _ _ _ => ret .undef) 32 (.ref 31) []

def awaited (mode : Hint) (operation : Body) : Body :=
  if mode == .sync then operation
  else .spawn operation fun promise => .awaiting promise (fun _ => .done)

def repeatDispose (mode : Hint) (s : Handles) : Body :=
  .perform disposeCall fun _ =>
    match beginDispose s mode 31 with
    | .error e => .raise e
    | .ok (_,[]) => awaited mode .done
    | .ok (_, _ :: _) => .perform unsupported .ret

def invoke (x : Int) (mode : Hint) (s : Handles) (b : Registered Code) : Body :=
  let immediate := match b.code with
    | .method code | .adopt _ code => Body.perform (call (callback x code) b) .ret
    | .defer code =>
      Body.perform (call (callback x code) b) fun _ =>
        match disposed s mode 31 with
        | .ok true =>
          (repeatDispose mode s).followedBy
            (.perform (write fun n => code.write.eval (locals x n)) fun _ => .done)
        | .ok false => .raise (.thrown (.big 0))
        | .error e => .raise e
  awaited (if b.kind == .sync then .sync else .async) immediate

def combine (prior : Resources.Completion Unit) : Generators.Exit → Resources.Completion Unit
  | .raised e => Resources.fail prior e
  | _ => prior

def loop (x : Int) (mode : Hint) (s : Handles) :
    Entries Code → Resources.Completion Unit → Body
  | [],.ok _ => .done
  | [],.error reason =>
    .perform (AsyncUsing.Model.materialize reason) fun value => .raise (.thrown value)
  | .empty :: _,_ => .perform unsupported .ret
  | .resource binding :: rest,prior =>
    (invoke x mode s binding).bindExit fun out => loop x mode s rest (combine prior out)

def catchObject (p : Program) (x : Int) (obj : Ref) : Action Val := fun h => do
  let id ← Resources.instanceRef h (.ref obj)
  let .prim (.big a) ← Resources.readField h id Resources.errorKey | none
  let .prim (.big b) ← Resources.readField h id Resources.suppressedKey | none
  let n ← log h
  return ⟨h,.ok (.big (p.both.body.eval (AsyncUsing.combined x n a b))),[]⟩

def handler (p : Program) (x : Int) : Abrupt → Body
  | .thrown (.prim (.big e)) => .perform AsyncIteration.Model.read fun
    | .prim (.big n) => AsyncUsing.Model.result (p.single.eval (catching x n e))
    | _ => .perform unsupported .ret
  | .thrown (.ref obj) => .perform (catchObject p x obj) fun
    | .prim (.big n) => AsyncUsing.Model.result ⟨p.both.rethrow,n⟩
    | _ => .perform unsupported .ret
  | other => .raise other

def fallback (p : Program) (x : Int) : Body :=
  .perform AsyncIteration.Model.read fun
    | .prim (.big n) => .ret (.big (p.fallback.eval (locals x n)))
    | _ => .perform unsupported .ret

def body (p : Program) (x : Int) (s : Handles) : Body :=
  .perform disposeCall fun _ =>
    match beginDispose s p.mode 31 with
    | .error e => .raise e
    | .ok (t,items) =>
      let release := awaited p.mode (loop x p.mode t items (.ok ()))
      let after := (repeatDispose p.mode t).followedBy (fallback p x)
      (release.tryCatch (handler p x)).followedBy after

def initial (h : Heap) : AsyncFunctions.State := {world := {heap := h},fresh := 100}

def execute (p : Program) (x : Int) (ticks : Nat) : Option (Ref × AsyncFunctions.State) := do
  let (s,h) ← prepare p x
  AsyncFunctions.run host (body p x s) ticks (initial h)

def completed (p : Program) (x : Int) := (execute p x p.turns).map AsyncIteration.Model.observe

def started : List Objects.Event :=
  [.call 32 (.ref 31) [],.call 8 .undef [],.call 32 (.ref 31) []]

def deferred (p : Program) (x : Int) : List Objects.Event :=
  started ++ [.define 16 logKey (.big (p.afterDefer x))]

def adopted (p : Program) (x : Int) : List Objects.Event :=
  deferred p x ++ [.call 7 .undef [.big (p.captured x)],.define 16 logKey (.big (p.afterAdopt x))]

def released (p : Program) (x : Int) : List Objects.Event :=
  adopted p x ++ [.call 5 (.ref 4) [],.define 16 logKey (.big (p.afterUse x))]

def events (p : Program) (x : Int) :=
  released p x ++ if p.ok then [.call 32 (.ref 31) []] else []

def finished (p : Program) (x : Int) (r : Reply) : Report :=
  ⟨some r.status,some (p.afterUse x),events p x,p.turns,[]⟩

theorem run (p : Program) (x : Int) (ticks : Nat) :
    execute p x ticks =
      AsyncFunctions.run host (body p x (prepared p x)) ticks (initial (heap p x)) := by
  simp [execute,setup]

end ECMA.DisposableStacks.Model
