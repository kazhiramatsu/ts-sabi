import ResourceLiteral

/- Block exit with an optional catch for nested SuppressedError.
   The closed program creates no observable objects except the
   resource literals and the fresh suppressed-error wrappers. No
   external getter, concurrent job, or promise observer runs while
   disposing. The resulting heap can therefore accompany the FIFO
   simulation without exposing any allocation to earlier callbacks. -/
namespace ECMA.Resources
open Objects
open AsyncFunctions (Arithmetic)

structure Program where
  decls : List Decl
  bodyFault : Option Arithmetic
  nested : Bool
  deriving DecidableEq

def Program.valid (p : Program) : Prop :=
  p.decls.all (fun d => d.value.valid) ∧
  (p.bodyFault.map Arithmetic.names).getD [] ⊆ [xName,logName]

instance (p : Program) : Decidable p.valid := by unfold Program.valid; infer_instance

def Program.body (p : Program) (x : Int) : Completion Unit :=
  match p.bodyFault with
  | none => .ok ()
  | some e => .error (.single (.thrown (.big (e.eval (locals x x)))))

theorem Program.throw_agrees (p : Program) (x : Int) (ok : p.valid)
    {e : Arithmetic} (fault : p.bodyFault = some e) :
    ∃ n, Effect.evaluate [xName,logName] [] (locals x x) e.expr = some (.ok (.big n)) ∧
      p.body x = .error (.single (.thrown (.big n))) := by
  have closed := ok.2
  rw [fault] at closed
  exact ⟨_,e.agrees _ closed,by simp [body,fault]⟩

def Program.cleanup (p : Program) (x : Int) : Disposal Int Unit :=
  dispose (handlers x) (entries p.decls 0).reverse x (p.body x)

theorem Program.order (p : Program) (x : Int) :
    (p.cleanup x).events.filterMap Event.called =
      ((entries p.decls 0).filterMap Entry.reference).reverse :=
  dispose_order _ _ _ _

theorem Program.failures (p : Program) (x : Int) :
    errors (p.cleanup x).out = ((p.cleanup x).events.filterMap Event.failure).reverse ++
      errors (p.body x) := suppressed_order _ _ _ _

def objectPrototype : Ref := 2
def engineError (_ : Error) : Val := .ref 3

-- All instanceof tests have either a bigint left operand or an object
-- constructed by Reason.materialize. Only those objects have this
-- prototype, and only own data properties of these objects are read.
def instanceRef (h : Heap) : Val → Option Ref
  | .ref p => if (h p).proto == some objectPrototype then some p else none
  | _ => none

def readField (h : Heap) (p : Ref) (key : Key) : Option Val := do
  let some ⟨.data v _,_,_⟩ := (h p).own key | none
  return v

theorem readField_get (h : Heap) (p : Ref) (key : Key) {v : Val} (hooks : Hooks)
    (hit : readField h p key = some v) :
    ordinaryGet hooks 1 p key (.ref p) h = some ⟨h,.ok v,[]⟩ := by
  unfold readField at hit
  split at hit
  · rename_i actual _ _ _ found
    cases hit
    simp [ordinaryGet,Bind.bind,bindAction,current,found,ret]
  · contradiction

def nestedValue (h : Heap) (e : Val) (log : Int) : Option Int := do
  let outer ← instanceRef h e
  let previous ← readField h outer suppressedKey
  let inner ← instanceRef h previous
  let oldest ← readField h inner suppressedKey
  _root_.guard (instanceRef h oldest).isNone
  let .prim (.big a) ← readField h outer errorKey | none
  let .prim (.big b) ← readField h inner errorKey | none
  let .prim (.big c) := oldest | none
  return log + a*100 + b*10 + c

structure Observation where
  heap : Heap
  first : Ref
  answer : Answer

def observe (nested : Bool) (first : Ref) (h : Heap) (log : Int) : Completion Unit → Observation
  | .ok _ => ⟨h,first,.ok log⟩
  | .error reason =>
    let (after,e) := reason.materialize engineError objectPrototype first h
    let caught := if nested then nestedValue after e log else none
    let answer := match caught with
      | some value => .ok value
      | none => .error (.thrown e)
    ⟨after,first + reason.depth,answer⟩

theorem observe_normal (nested : Bool) (first : Ref) (h : Heap) (log : Int) :
    (observe nested first h log (.ok ())).answer = .ok log := rfl

theorem observe_throw (first : Ref) (h : Heap) (log : Int) (reason : Reason) :
    (observe false first h log (.error reason)).answer =
      .error (.thrown (reason.materialize engineError objectPrototype first h).2) := rfl

theorem nested_catch (h : Heap) (first : Ref) (log a b c : Int) :
    (observe true first h log (.error (.suppressed (.thrown (.big a))
      (.suppressed (.thrown (.big b)) (.single (.thrown (.big c))))))).answer =
        .ok (log + a*100 + b*10 + c) := by
  simp [observe,Reason.materialize,Reason.depth,reasonValue,nestedValue,instanceRef,readField,
    suppressedObject,Obj.own,List.lookup,Val.big,_root_.guard,
    show (suppressedKey == errorKey) = false from rfl]

theorem observe_fresh (nested : Bool) (first : Ref) (h : Heap) (log : Int) (out : Completion Unit) :
    first ≤ (observe nested first h log out).first := by
  cases out <;> simp [observe]

def Program.heap (p : Program) : Heap := objects p.decls 0 (fun _ => {})

def Program.observation (p : Program) (x : Int) : Observation :=
  let d := p.cleanup x
  observe p.nested (receiver p.decls.length) p.heap d.state d.out

def Program.execute (p : Program) (x : Int) (host : Promises.Host) : Option Promises.State := do
  let allocated ← prepare p.decls 0 [] (fun _ => {})
  let .ok stack := allocated.result | none
  let d := dispose (handlers x) stack x (p.body x)
  let o := observe p.nested (receiver p.decls.length) allocated.heap d.state d.out
  run host o.first o.heap d.events o.answer

theorem Program.prepared_run (p : Program) (x : Int) (host : Promises.Host) :
    p.execute x host = run host (p.observation x).first (p.observation x).heap
      (p.cleanup x).events (p.observation x).answer := by
  simp [execute,prepared,observation,heap,cleanup]

theorem Program.total (p : Program) (x : Int) (host : Promises.Host) :
    let o := p.observation x
    ∃ t, p.execute x host = some t ∧
      t.promises 1 = some (.settled (outcome o.answer)) ∧ t.jobs = [] ∧
      t.heap = o.heap ∧
      Promises.QueueTrace host {heap := o.heap} (jobs o.first (p.cleanup x).events) t := by
  rw [prepared_run]
  have later : 1 < (p.observation x).first :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (show 1 < 4 from by decide)
      (Nat.le_add_right _ _)) (observe_fresh _ _ _ _ _)
  exact run_total _ later _ _ _

end ECMA.Resources
