import ObjectScriptAccess

/- ECMA-262 (2025) §14.15.3, statements inside a strict function.
   The only normal statement value of interest is fall-through. An
   early return carries a bigint, and a throw carries a bigint or an
   intrinsic TypeError. Catch clauses in this grammar have no binding. -/
namespace ECMA.Objects.Script

def recover (a b : M α) : M α := fun s =>
  let before := a s
  match before.result with
  | .ok _ => before
  | .error _ =>
    let after := b before.state
    { after with events := fun x => before.events x ++ after.events x }

def handle (a b : Action α) : Action α := fun s => do
  let before ← a s
  match before.result with
  | .ok _ => some before
  | .error _ =>
    let after ← b before.heap
    some { after with events := before.events ++ after.events }

theorem Sim.recover {layout : Layout} {f : Int → α → β} {a b : M α}
    {l r : Int → Action β} (first : Sim layout f a l) (backup : Sim layout f b r) :
    Sim layout f (Script.recover a b) (fun x => handle (l x) (r x)) := by
  intro x s
  have step := first x s
  cases h : a s with
  | mk t result events =>
    rw [h] at step
    cases result <;>
      simp only [handle, step, Script.recover, h, Run.actual, materialize,
        Option.bind_eq_bind, Option.bind_some, backup x t]

def finish (a b : M (Option α)) : M (Option α) := fun s =>
  let before := a s
  let after := b before.state
  let result := match after.result with
    | .ok none => before.result
    | _ => after.result
  ⟨after.state, result, fun x => before.events x ++ after.events x⟩

def cleanup (a b : Action (Option α)) : Action (Option α) := fun s => do
  let before ← a s
  let after ← b before.heap
  let result := match after.result with
    | .ok none => before.result
    | _ => after.result
  some ⟨after.heap, result, before.events ++ after.events⟩

def optional (x : Int) (value : Option Linear) := value.map (number x)

theorem Sim.finish {layout : Layout} {a b : M (Option Linear)}
    {l r : Int → Action (Option Int)}
    (first : Sim layout optional a l) (last : Sim layout optional b r) :
    Sim layout optional (Script.finish a b) (fun x => cleanup (l x) (r x)) := by
  intro x s
  simp only [Script.finish, cleanup, first x s, Run.actual, Option.bind_eq_bind,
    Option.bind_some, last x (a s).state]
  cases (b (a s).state).result with
  | error e => rfl
  | ok u => cases u <;> rfl

inductive Stmt where
  | skip
  | write (dst : Place) (value : Expr Place)
  | discard (value : Expr Place)
  | assign (dst : Place) (sources : List Place)
  | exit (value : Expr Place)
  | raise (reason : Expr Place)
  | seq (first next : Stmt)
  | handle (body handler : Stmt)
  | cleanup (body finalizer : Stmt)
  deriving DecidableEq, Repr

def Stmt.reduce (code : Code) : Stmt → M (Option Linear)
  | .skip => done none
  | .write dst e => do
    let v ← e.reduce (constant 0) code.read
    code.write dst v
    done none
  | .discard e => do
    let _ ← e.reduce (constant 0) code.read
    done none
  | .assign dst sources => do
    code.assign dst sources
    done none
  | .exit e => do
    let result ← e.reduce (constant 0) code.read
    done (some result)
  | .raise e => do
    let reason ← e.reduce (constant 0) code.read
    fail (.thrown reason)
  | .seq a b => do
    match ← a.reduce code with
    | none => b.reduce code
    | some v => done (some v)
  | .handle a b => recover (a.reduce code) (b.reduce code)
  | .cleanup a b => finish (a.reduce code) (b.reduce code)

def Stmt.exec (c : Code) (x : Int) : Stmt → Action (Option Int)
  | .skip => ret none
  | .write dst e => do
    let v ← e.eval x 0 (c.get x)
    setValue (c.hooks x) dst.addr (.big v)
    ret none
  | .discard e => do
    let _ ← e.eval x 0 (c.get x)
    ret none
  | .assign dst sources => do
    let _ ← c.copy x dst sources
    ret none
  | .exit e => do
    let result ← e.eval x 0 (c.get x)
    ret (some result)
  | .raise e => do
    let reason ← e.eval x 0 (c.get x)
    abrupt (.thrown (.big reason))
  | .seq a b => do
    match ← a.exec c x with
    | none => b.exec c x
    | some v => ret (some v)
  | .handle a b => Script.handle (a.exec c x) (b.exec c x)
  | .cleanup a b => Script.cleanup (a.exec c x) (b.exec c x)

theorem Code.eval_sim (c : Code) (e : Expr Place) :
    Sim c.layout number (e.reduce (constant 0) c.read) (fun x => e.eval x 0 (c.get x)) := by
  simpa only [number_const] using Expr.sim (get := c.get) c.get_sim (constant 0) e

theorem Stmt.sim (c : Code) (body : Stmt) :
    Sim c.layout optional (body.reduce c) (fun x => body.exec c x) := by
  induction body with
  | skip => exact Sim.done c.layout optional none
  | write dst e =>
    simp only [reduce, exec]
    apply Sim.bind (c.eval_sim e)
    intro v
    apply Sim.bind (c.write_sim dst v)
    exact fun _ => Sim.done c.layout optional none
  | discard e =>
    simp only [reduce, exec]
    apply Sim.bind (c.eval_sim e)
    exact fun _ => Sim.done c.layout optional none
  | assign dst sources =>
    simp only [reduce, exec]
    apply Sim.bind (c.assign_sim dst sources)
    exact fun _ => Sim.done c.layout optional none
  | exit e =>
    simp only [reduce, exec]
    apply Sim.bind (c.eval_sim e)
    exact fun v => Sim.done c.layout optional (some v)
  | raise e =>
    simp only [reduce, exec]
    apply Sim.bind (c.eval_sim e)
    exact fun reason => Sim.fail c.layout optional (.thrown reason)
  | seq a b l r =>
    simp only [reduce, exec]
    apply Sim.bind l
    intro v
    cases v with
    | none => exact r
    | some value => exact Sim.done c.layout optional (some value)
  | handle a b l r => exact l.recover r
  | cleanup a b l r => exact l.finish r

-- Initializers are closed apart from the input. No getter runs during
-- allocation. Each invocation receives its own locations, so their
-- values and closures cannot leak into subsequent calls.
def initialLinear : Locals.Expr → Linear
  | .input => input
  | .value => constant 0
  | .lit n => constant n
  | .add a b => (initialLinear a).add (initialLinear b)
  | .sub a b => (initialLinear a).sub (initialLinear b)
  | .scale k a => (initialLinear a).scale k

@[simp] theorem initial_value (x : Int) (expr : Locals.Expr) :
    number x (initialLinear expr) = expr.eval x 0 := by
  induction expr <;> simp_all [initialLinear, Locals.Expr.eval]

structure Program where
  data : List Locals.Expr
  accessors : List Accessor
  body : Stmt
  deriving DecidableEq

def Program.initExpr (p : Program) (i : Nat) := p.data[i]?.getD (.lit 0)
def Program.initial (p : Program) : Store := fun i => initialLinear (p.initExpr i)
def Program.code (p : Program) : Code :=
  fun i => p.accessors[i]?.getD ⟨⟨[], false, .lit 0⟩, none⟩

def Program.allocate (p : Program) (x : Int) : Heap
  | 0 | 1 => {}
  | k+2 =>
    if k % 4 = 0 then dataObj ((p.initExpr (k/4)).eval x 0)
    else if k % 4 = 1 then accessorObj p.code.layout (k/4)
    else {}

theorem Program.allocated (p : Program) (x : Int) :
    p.allocate x = heap p.code.layout p.initial x := by
  funext addr
  match addr with
  | 0 | 1 => rfl
  | k+2 => simp [allocate, heap, initial]

def Program.run (p : Program) (x : Int) := p.body.exec p.code x (p.allocate x)
def Program.symbolic (p : Program) := p.body.reduce p.code p.initial
def Program.out (p : Program) (x : Int) := p.symbolic.actual p.code.layout optional x

theorem Program.executes (p : Program) (x : Int) :
    p.run x = some (p.out x) := by
  rw [run, allocated]
  exact p.body.sim p.code x p.initial

theorem Program.accessors_unchanged (p : Program) (x : Int) (i : Nat) :
    (p.out x).heap (accessorRef i) = p.allocate x (accessorRef i) := by
  simp [out, Run.actual, p.allocated]

end ECMA.Objects.Script
