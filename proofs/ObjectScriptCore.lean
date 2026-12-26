import ObjectLocal
import ObjectAssignLaws

/- An executable symbolic semantics for finite, straight-line object
   programs. Each number is a pair of integer coefficients. All object
   operations in the concrete semantics use ECMA.Objects.Action. Sim
   relates one symbolic run to actual runs at *every* bigint input,
   including their heaps, normal or abrupt results, and ordered events. -/
namespace ECMA.Objects.Script
open Classes (key)

structure Linear where
  base : Int
  slope : Int
  deriving DecidableEq, Repr

def input : Linear := ⟨0, 1⟩
def constant (v : Int) : Linear := ⟨v, 0⟩
def number (x : Int) (e : Linear) := e.base + x * e.slope
def big (x : Int) (e : Linear) := Val.big (number x e)

def Linear.add (a b : Linear) := Linear.mk (a.base + b.base) (a.slope + b.slope)
def Linear.sub (a b : Linear) := Linear.mk (a.base - b.base) (a.slope - b.slope)
def Linear.scale (factor : Int) (a : Linear) := Linear.mk (factor * a.base) (factor * a.slope)

@[simp] theorem number_input (x : Int) : number x input = x := by simp [input, number]
@[simp] theorem number_const (x v : Int) : number x (constant v) = v := by simp [constant, number]

@[simp] theorem number_add (x : Int) (a b : Linear) :
    number x (a.add b) = number x a + number x b := by
  simp only [number, Linear.add, Int.mul_add]
  omega

@[simp] theorem number_sub (x : Int) (a b : Linear) :
    number x (a.sub b) = number x a - number x b := by
  simp only [number, Linear.sub, Int.mul_sub]
  omega

@[simp] theorem number_scale (x k : Int) (a : Linear) :
    number x (a.scale k) = k * number x a := by
  simp only [number, Linear.scale, Int.mul_add]
  rw [Int.mul_left_comm x k]

theorem Linear.agree {a b : Linear} (atZero : number 0 a = number 0 b)
    (atOne : number 1 a = number 1 b) : a = b := by
  cases a
  cases b
  simp [number] at *
  omega

-- Separate the data objects, accessor objects and their closures in
-- fresh locations. Only addresses chosen by the lexical reader can
-- be used. Each object has exactly one own enumerable property.
inductive Place where
  | data (index : Nat)
  | accessor (index : Nat)
  deriving DecidableEq, Repr

def dataRef (i : Nat) := 4 * i + 2
def accessorRef (i : Nat) := 4 * i + 3
def getterRef (i : Nat) := 4 * i + 4
def setterRef (i : Nat) := 4 * i + 5

def Place.addr : Place → Ref
  | .data i => dataRef i
  | .accessor i => accessorRef i

abbrev Store := Nat → Linear
abbrev Layout := Nat → Bool

def change (s : Store) (i : Nat) (v : Linear) : Store := fun j => if i = j then v else s j
def dataObj (v : Int) := Locals.cell (some v)

def accessorDesc (layout : Layout) (i : Nat) : Descriptor :=
  let setter := if layout i then some (setterRef i) else none
  ⟨.accessor (some (getterRef i)) setter, true, true⟩

def accessorObj (layout : Layout) (i : Nat) : Obj :=
  {proto := some 0, props := [(key, accessorDesc layout i)]}

def heap (layout : Layout) (s : Store) (x : Int) : Heap
  | 0 | 1 => {}
  | k+2 =>
    if k % 4 = 0 then dataObj (number x (s (k/4)))
    else if k % 4 = 1 then accessorObj layout (k/4)
    else {}

@[simp] theorem data_at (layout : Layout) (s : Store) (x : Int) (i : Nat) :
    heap layout s x (dataRef i) = dataObj (number x (s i)) := by
  rw [dataRef, heap]
  simp [show 4*i % 4 = 0 by omega, show 4*i / 4 = i by omega]

@[simp] theorem accessor_at (layout : Layout) (s : Store) (x : Int) (i : Nat) :
    heap layout s x (accessorRef i) = accessorObj layout i := by
  change heap layout s x (4*i+1+2) = _
  rw [heap]
  simp [show (4*i+1) % 4 = 1 by omega, show (4*i+1) / 4 = i by omega]

theorem heap_changed (layout : Layout) (s : Store) (x : Int) (i : Nat) (v : Linear) :
    heap layout (change s i v) x =
      put (heap layout s x) (dataRef i) (dataObj (number x v)) := by
  funext r
  by_cases eq : r = dataRef i
  · subst r
    simp [change]
  rw [put_other _ _ eq]
  match r with
  | 0 | 1 => rfl
  | k+2 =>
    rw [heap, heap]
    split
    · have ne : i ≠ k / 4 := by
        change k+2 ≠ 4*i+2 at eq
        rename_i mod
        have div := Nat.mod_add_div k 4
        rw [mod, Nat.zero_add] at div
        intro hi
        exact eq (by rw [hi, div])
      simp [change, ne]
    · rfl

inductive Fault where
  | thrown (value : Linear)
  | typeError
  deriving DecidableEq

def actualFault (x : Int) : Fault → Abrupt
  | .thrown e => .thrown (big x e)
  | .typeError => .error .typeError

def materialize (f : Int → α → β) (x : Int) : Except Fault α → Except Abrupt β
  | .ok a => .ok (f x a)
  | .error e => .error (actualFault x e)

structure Run (α : Type) where
  state : Store
  result : Except Fault α
  events : Int → List Event

def Run.actual (layout : Layout) (f : Int → α → β) (x : Int) (r : Run α) : Finish β :=
  ⟨heap layout r.state x, materialize f x r.result, r.events x⟩

def M (α : Type) := Store → Run α

def done (v : α) : M α := fun s => ⟨s, .ok v, fun _ => []⟩
def fail (e : Fault) : M α := fun s => ⟨s, .error e, fun _ => []⟩
def log (event : Int → Event) : M Unit := fun s => ⟨s, .ok (), fun x => [event x]⟩

def bindM (a : M α) (k : α → M β) : M β := fun s =>
  let r := a s
  match r.result with
  | .error e => ⟨r.state, .error e, r.events⟩
  | .ok v =>
    let t := k v r.state
    ⟨t.state, t.result, fun x => r.events x ++ t.events x⟩

instance : Monad M where
  pure := done
  bind := bindM

def unit (_ : Int) (a : Unit) := a

def Sim (layout : Layout) (f : Int → α → β) (sym : M α) (js : Int → Action β) : Prop :=
  ∀ (x : Int) (s : Store), js x (heap layout s x) = some ((sym s).actual layout f x)

variable {layout : Layout} {f : Int → α → β} {g : Int → γ → δ}

theorem Sim.done (layout : Layout) (f : Int → α → β) (v : α) :
    Sim layout f (Script.done v) (fun x => ret (f x v)) := fun _ _ => rfl

theorem Sim.fail (layout : Layout) (f : Int → α → β) (e : Fault) :
    Sim layout f (Script.fail e) (fun x => abrupt (actualFault x e)) := fun _ _ => rfl

theorem Sim.log (layout : Layout) (event : Int → Event) :
    Sim layout unit (Script.log event) (fun x => emit (event x)) := fun _ _ => rfl

theorem Sim.bind {a : M α} {b : α → M γ} {run : Int → Action β} {next : Int → β → Action δ}
    (left : Sim layout f a run)
    (right : ∀ v, Sim layout g (b v) (fun x => next x (f x v))) :
    Sim layout g (a >>= b) (fun x => run x >>= next x) := by
  intro x s
  have step := left x s
  change (run x >>= next x) _ = some ((bindM a b s).actual layout g x)
  unfold bindM
  cases h : a s with
  | mk t result events =>
    rw [h] at step
    cases result with
    | error e => exact bind_error step _
    | ok v => exact bind_ok step (right v x t)

-- The same grammar allows reads of previously declared data cells
-- inside closures and reads of either kind of object in the caller.
inductive Expr (ι : Type) where
  | input
  | arg
  | lit (v : Int)
  | read (slot : ι)
  | add (a b : Expr ι)
  | sub (a b : Expr ι)
  | scale (k : Int) (a : Expr ι)
  deriving DecidableEq, Repr

def Expr.reduce (arg : Linear) (read : ι → M Linear) : Expr ι → M Linear
  | .input => done Script.input
  | .arg => done arg
  | .lit v => done (constant v)
  | .read slot => read slot
  | .add a b => do
    let l ← a.reduce arg read
    let r ← b.reduce arg read
    done (l.add r)
  | .sub a b => do
    let l ← a.reduce arg read
    let r ← b.reduce arg read
    done (l.sub r)
  | .scale k a => do
    let v ← a.reduce arg read
    done (v.scale k)

def Expr.eval (x arg : Int) (read : ι → Action Int) : Expr ι → Action Int
  | .input => ret x
  | .arg => ret arg
  | .lit v => ret v
  | .read slot => read slot
  | .add a b => do
    let l ← a.eval x arg read
    let r ← b.eval x arg read
    ret (l + r)
  | .sub a b => do
    let l ← a.eval x arg read
    let r ← b.eval x arg read
    ret (l - r)
  | .scale k a => do
    let v ← a.eval x arg read
    ret (k * v)

theorem Expr.sim {read : ι → M Linear} {get : Int → ι → Action Int}
    (agree : ∀ i, Sim layout number (read i) (fun x => get x i)) (arg : Linear) (e : Expr ι) :
    Sim layout number (e.reduce arg read) (fun x => e.eval x (number x arg) (get x)) := by
  induction e with
  | input => simpa only [reduce, eval, number_input] using Sim.done layout number Script.input
  | arg => exact Sim.done layout number arg
  | lit v => simpa only [reduce, eval, number_const] using Sim.done layout number (constant v)
  | read i => exact agree i
  | add a b l r =>
    simp only [reduce, eval]
    apply Sim.bind l
    intro u
    apply Sim.bind r
    intro v
    simpa only [number_add] using Sim.done layout number (u.add v)
  | sub a b l r =>
    simp only [reduce, eval]
    apply Sim.bind l
    intro u
    apply Sim.bind r
    intro v
    simpa only [number_sub] using Sim.done layout number (u.sub v)
  | scale k a l =>
    simp only [reduce, eval]
    apply Sim.bind l
    intro v
    simpa only [number_scale] using Sim.done layout number (v.scale k)

end ECMA.Objects.Script
