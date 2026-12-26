import ObjectScriptCore

/- Captured objects in an accessor are ordinary data cells. Consequently
   closure evaluation does not recursively dispatch other accessors, even
   when Object.assign has aliased source and destination objects. -/
namespace ECMA.Objects.Script
open Classes (key)

theorem then_done (m : M α) : (m >>= done) = m := by
  funext s
  change bindM m _ s = _
  unfold bindM
  cases m s with
  | mk t result events =>
    cases result <;> simp [done]

theorem Sim.convert {layout : Layout} {a : M α} {run : Int → Action β}
    {f : Int → α → β} {g : Int → α → γ} (left : Sim layout f a run)
    (k : β → Action γ) (steps : ∀ x v, k (f x v) = ret (g x v)) :
    Sim layout g a (fun x => run x >>= k) := by
  have result := Sim.bind (b := Script.done) (next := fun _ => k) (g := g) left
    (fun v => by simp only [steps]; exact Sim.done layout g v)
  rwa [then_done] at result

def requireBig : Val → Action Int
  | .prim (.big n) => ret n
  | _ => typeError

def readData (i : Nat) : M Linear := fun s => ⟨s, .ok (s i), fun _ => []⟩

def writeData (i : Nat) (v : Linear) : M Unit := fun s =>
  ⟨change s i v, .ok (), fun x => [.define (dataRef i) key (big x v)]⟩

def getValue (h : Hooks) (i : Ref) := ordinaryGet h 1 i key (.ref i)
def setValue (h : Hooks) (i : Ref) (v : Val) :=
  requireSet (ordinarySet h 1 i key v (.ref i))

theorem resolveData (layout : Layout) (s : Store) (x : Int) (i : Nat) :
    Resolves (heap layout s x) key (dataRef i) 1
      (some ⟨.data (big x (s i)) true, true, true⟩) := by
  apply Resolves.own
  rw [data_at]
  rfl'

theorem readData_sim (layout : Layout) (h : Int → Hooks) (i : Nat) :
    Sim layout big (readData i) (fun x => getValue (h x) (dataRef i)) := by
  intro x s
  exact (resolveData layout s x i).get 0

theorem writeData_sim (layout : Layout) (h : Int → Hooks) (i : Nat) (v : Linear) :
    Sim layout unit (writeData i v) (fun x => setValue (h x) (dataRef i) (big x v)) := by
  intro x s
  have step := (resolveData layout s x i).writable
    (v := big x v) (y := dataRef i) (hooks := h x)
    (old := big x (s i)) (newDesc := ⟨.data (big x v) true, true, true⟩)
    rfl (by rw [data_at]; rfl') 0
  rw [data_at] at step
  simp only [writeData, Run.actual, heap_changed]
  exact bind_ok (ys := []) step rfl

def evalData (i : Nat) : Action Int := getValue Locals.noHooks (dataRef i) >>= requireBig

theorem evalData_sim (layout : Layout) (i : Nat) :
    Sim layout number (readData i) (fun _ => evalData i) :=
  (readData_sim layout (fun _ => Locals.noHooks) i).convert requireBig (fun _ _ => rfl)

def evalInner (x arg : Int) (e : Expr Nat) := e.eval x arg evalData

theorem evalInner_sim (layout : Layout) (arg : Linear) (e : Expr Nat) :
    Sim layout number (e.reduce arg readData) (fun x => evalInner x (number x arg) e) :=
  Expr.sim (fun i => evalData_sim layout i) arg e

structure Update where
  dst : Nat
  rhs : Expr Nat
  deriving DecidableEq, Repr

def writes (arg : Linear) : List Update → M Unit
  | [] => done ()
  | w :: rest => do
    let v ← w.rhs.reduce arg readData
    writeData w.dst v
    writes arg rest

def applyWrites (x arg : Int) : List Update → Action Unit
  | [] => ret ()
  | w :: rest => do
    let n ← evalInner x arg w.rhs
    setValue Locals.noHooks (dataRef w.dst) (.big n)
    applyWrites x arg rest

theorem writes_sim (layout : Layout) (arg : Linear) (ws : List Update) :
    Sim layout unit (writes arg ws) (fun x => applyWrites x (number x arg) ws) := by
  induction ws with
  | nil => exact Sim.done layout unit ()
  | cons w ws ih =>
    simp only [writes, applyWrites]
    apply Sim.bind (evalInner_sim layout arg w.rhs)
    intro v
    apply Sim.bind (writeData_sim layout (fun _ => Locals.noHooks) w.dst v)
    exact fun _ => ih

structure Getter where
  updates : List Update
  throws : Bool
  value : Expr Nat
  deriving DecidableEq, Repr

structure Setter where
  updates : List Update
  throws : Option (Expr Nat)
  deriving DecidableEq, Repr

structure Accessor where
  getter : Getter
  setter : Option Setter
  deriving DecidableEq, Repr

def Getter.reduce (body : Getter) : M Linear := do
  writes (constant 0) body.updates
  let v ← body.value.reduce (constant 0) readData
  if body.throws then fail (.thrown v) else done v

def Getter.invoke (x : Int) (body : Getter) : Action Val := do
  applyWrites x 0 body.updates
  let v ← evalInner x 0 body.value
  if body.throws then abrupt (.thrown (.big v)) else ret (.big v)

theorem Getter.sim (layout : Layout) (body : Getter) :
    Sim layout big body.reduce (fun x => body.invoke x) := by
  have ws := writes_sim layout (constant 0) body.updates
  have ex := evalInner_sim layout (constant 0) body.value
  simp only [number_const] at ws ex
  simp only [reduce, invoke]
  apply Sim.bind ws
  intro
  apply Sim.bind ex
  intro v
  cases h : body.throws with
  | true => exact Sim.fail layout big (.thrown v)
  | false => exact Sim.done layout big v

def undef (_ : Int) (_ : Unit) := Val.undef

def Setter.reduce (body : Setter) (v : Linear) : M Unit := do
  writes v body.updates
  match body.throws with
  | some e =>
    let reason ← e.reduce v readData
    fail (.thrown reason)
  | none => done ()

def Setter.invoke (x arg : Int) (body : Setter) : Action Val := do
  applyWrites x arg body.updates
  match body.throws with
  | some e =>
    let reason ← evalInner x arg e
    abrupt (.thrown (.big reason))
  | none => ret .undef

theorem Setter.sim (layout : Layout) (body : Setter) (v : Linear) :
    Sim layout undef (body.reduce v) (fun x => body.invoke x (number x v)) := by
  simp only [reduce, invoke]
  apply Sim.bind (writes_sim layout v body.updates)
  intro
  cases body.throws with
  | none => exact Sim.done layout undef ()
  | some e =>
    apply Sim.bind (evalInner_sim layout v e)
    exact fun reason => Sim.fail layout undef (.thrown reason)

abbrev Code := Nat → Accessor

def Code.layout (c : Code) : Layout := fun i => (c i).setter.isSome

def Code.hooks (c : Code) (x : Int) : Hooks := fun fn _ args =>
  let i := (fn-4)/4
  match args with
  | [] => if fn = getterRef i then (c i).getter.invoke x else unsupported
  | [.prim (.big v)] =>
    if fn = setterRef i then
      match (c i).setter with
      | some body => body.invoke x v
      | none => unsupported
    else unsupported
  | _ => unsupported

theorem Code.getter_hook (c : Code) (x : Int) (i : Nat) (self : Val) :
    c.hooks x (getterRef i) self [] = (c i).getter.invoke x := by
  simp [hooks, show (getterRef i - 4)/4 = i by unfold getterRef; omega]

theorem Code.setter_hook (c : Code) (x : Int) (i : Nat) (self : Val) (v : Int)
    {body : Setter} (h : (c i).setter = some body) :
    c.hooks x (setterRef i) self [.big v] = body.invoke x v := by
  simp [hooks, Val.big, show (setterRef i - 4)/4 = i by unfold setterRef; omega, h]

def Code.read (c : Code) : Place → M Linear
  | .data i => readData i
  | .accessor i => do
    log (fun _ => .call (getterRef i) (.ref (accessorRef i)) [])
    (c i).getter.reduce

def Code.write (c : Code) (p : Place) (v : Linear) : M Unit :=
  match p with
  | .data i => writeData i v
  | .accessor i =>
    match (c i).setter with
    | none => fail .typeError
    | some body => do
      log (fun x => .call (setterRef i) (.ref (accessorRef i)) [big x v])
      body.reduce v

theorem resolveAccessor (layout : Layout) (s : Store) (x : Int) (i : Nat) :
    Resolves (heap layout s x) key (accessorRef i) 1 (some (accessorDesc layout i)) := by
  apply Resolves.own
  rw [accessor_at]
  rfl'

theorem Code.read_sim (c : Code) (p : Place) :
    Sim c.layout big (c.read p) (fun x => getValue (c.hooks x) p.addr) := by
  cases p with
  | data i => exact readData_sim c.layout c.hooks i
  | accessor i =>
    intro x s
    have body := (c i).getter.sim c.layout x s
    dsimp only [Run.actual] at body
    rw [← c.getter_hook x i (.ref (accessorRef i))] at body
    exact (resolveAccessor c.layout s x i).getter (f := getterRef i)
      (setter := if c.layout i then some (setterRef i) else none) rfl body 0

theorem Code.write_sim (c : Code) (p : Place) (v : Linear) :
    Sim c.layout unit (c.write p v) (fun x => setValue (c.hooks x) p.addr (big x v)) := by
  cases p with
  | data i => exact writeData_sim c.layout c.hooks i v
  | accessor i =>
    intro x s
    have path := resolveAccessor c.layout s x i
    simp only [write]
    cases h : (c i).setter with
    | none =>
      have no : c.layout i = false := by simp [layout, h]
      have neg : ordinarySet (c.hooks x) (1+0) (accessorRef i) key (big x v)
          (.ref (accessorRef i)) (heap c.layout s x) =
          some ⟨heap c.layout s x, .ok false, []⟩ := by
        rw [path.set 0, setDescriptor, accessorDesc]
        simp [no, ret]
      exact bind_ok (ys := []) neg rfl
    | some body =>
      have kind : (accessorDesc c.layout i).kind =
          .accessor (some (getterRef i)) (some (setterRef i)) := by
        simp [accessorDesc, layout, h]
      have step := body.sim c.layout v x s
      dsimp only [Run.actual] at step
      rw [← c.setter_hook x i (.ref (accessorRef i)) (number x v) h] at step
      cases run : body.reduce v s with
      | mk t r ev =>
        rw [run] at step
        simp only [Bind.bind, bindM, log, run, Run.actual, List.singleton_append]
        cases r with
        | error e => exact bind_error (path.setter_error kind step 0) _
        | ok u =>
          have sent := path.setter_ok kind step 0
          have accepted := bind_ok (next := fun yes => if yes then ret () else typeError)
            (u := heap c.layout t x) (r := .ok ()) (ys := []) sent rfl
          cases u
          rw [List.append_nil] at accepted
          exact accepted

def Code.get (c : Code) (x : Int) (p : Place) : Action Int :=
  getValue (c.hooks x) p.addr >>= requireBig

theorem Code.get_sim (c : Code) (p : Place) :
    Sim c.layout number (c.read p) (fun x => c.get x p) :=
  (c.read_sim p).convert requireBig (fun _ _ => rfl)

-- Object.assign snapshots each source separately, then consults its
-- own descriptor. These objects have exactly one visible own key.
theorem Place.visible (layout : Layout) (s : Store) (x : Int) (p : Place) :
    (heap layout s x p.addr).ownKeys = [key] ∧
      ∃ d, (heap layout s x p.addr).own key = some d ∧ d.enumerable = true := by
  cases p with
  | data i =>
    simp only [addr, data_at]
    exact ⟨by rfl', _, by rfl', rfl⟩
  | accessor i =>
    simp only [addr, accessor_at]
    exact ⟨by rfl', _, by rfl', rfl⟩

theorem copy_singleton {m : Methods} {dst src : Ref} {s t : Heap}
    {r : Except Abrupt Unit} {events : List Event}
    (copied : copyKey m dst src key s = some ⟨t, r, events⟩) :
    copyKeys m dst src [key] s = some ⟨t, r, events⟩ := by
  cases r with
  | error e => exact (Copies.stop copied).sound
  | ok u =>
    cases u
    have step := (Copies.next copied Copies.done).sound
    rwa [List.append_nil] at step

theorem assign_singleton {h : Hooks} {dst src : Ref} {s t : Heap}
    {r : Except Abrupt Unit} {events : List Event}
    (keys : (s src).ownKeys = [key])
    (copied : copyKey (ordinary h 1) dst src key s = some ⟨t, r, events⟩) :
    assignOne (ordinary h 1) dst (.ref src) s =
      some ⟨t, r, .keys src [key] :: events⟩ := by
  rw [← keys]
  apply assign_snapshot
  rw [keys]
  exact copy_singleton copied

def Code.one (c : Code) (dst src : Place) : M Unit := do
  log (fun _ => .keys src.addr [key])
  log (fun _ => .inspect src.addr key)
  let v ← c.read src
  c.write dst v

theorem Code.one_sim (c : Code) (dst src : Place) :
    Sim c.layout unit (c.one dst src) (fun x =>
      assignOne (ordinary (c.hooks x) 1) dst.addr (.ref src.addr)) := by
  intro x s
  obtain ⟨keys, d, found, visible⟩ := src.visible c.layout s x
  have got := c.read_sim src x s
  dsimp only [Run.actual, getValue] at got
  cases step : c.read src s with
  | mk t result events =>
    rw [step] at got
    simp only [one, Bind.bind, bindM, log, step, Run.actual, List.singleton_append]
    cases result with
    | error e =>
      exact assign_singleton keys (copy_get_error dst.addr found visible got)
    | ok v =>
      have sent := c.write_sim dst v x t
      dsimp only [Run.actual, setValue] at sent
      exact assign_singleton keys (copy_after_get found visible got sent)

def Code.assign (c : Code) (dst : Place) : List Place → M Unit
  | [] => done ()
  | src :: rest => do
    c.one dst src
    c.assign dst rest

def Code.copy (c : Code) (x : Int) (dst : Place) (sources : List Place) : Action Val :=
  objectAssign (ordinary (c.hooks x) 1) dst.addr (sources.map fun p => .ref p.addr)

theorem Code.assign_sim (c : Code) (dst : Place) (sources : List Place) :
    Sim c.layout (fun _ _ => Val.ref dst.addr) (c.assign dst sources)
      (fun x => c.copy x dst sources) := by
  induction sources with
  | nil => exact Sim.done c.layout (fun _ _ => Val.ref dst.addr) ()
  | cons src rest ih =>
    simp only [assign, copy, List.map_cons, objectAssign]
    apply Sim.bind (c.one_sim dst src)
    exact fun _ => ih

end ECMA.Objects.Script
