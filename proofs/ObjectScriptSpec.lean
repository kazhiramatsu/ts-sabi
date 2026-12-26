import ObjectScriptExec

/- The postcondition receives the final values of arbitrarily many
   chosen data cells in signature order. Reads for this observation do
   not invoke accessors. The argument and the outcome may be compared
   with affine expressions involving all of these final cells. -/
namespace ECMA.Objects.Script
open Classes (key)
open Source

structure Observation where
  input : Int
  result : Option Int
  threw : Bool
  reason : Option Int
  cells : List Int
  deriving DecidableEq, Repr

structure Summary where
  result : Option Linear
  threw : Bool
  reason : Option Linear
  cells : List Linear
  deriving DecidableEq, Repr

def Summary.atInput (summary : Summary) (x : Int) : Observation :=
  ⟨x, optional x summary.result, summary.threw,
    optional x summary.reason, summary.cells.map (number x)⟩

def summarize (r : Run (Option Linear)) (indices : List Nat) : Summary :=
  let cells := indices.map r.state
  match r.result with
  | .ok v => ⟨v, false, none, cells⟩
  | .error (.thrown reason) => ⟨none, true, some reason, cells⟩
  | .error .typeError => ⟨none, true, none, cells⟩

def ownBig (s : Heap) (i : Nat) : Option Int := do
  let some d := (s (dataRef i)).own key | none
  let .data (.prim (.big v)) _ := d.kind | none
  return v

def observe (x : Int) (indices : List Nat) (out : Finish (Option Int)) : Option Observation := do
  let cells ← indices.mapM (ownBig out.heap)
  match out.result with
  | .ok v => return ⟨x, v, false, none, cells⟩
  | .error (.thrown (.prim (.big reason))) => return ⟨x, none, true, some reason, cells⟩
  | .error (.error .typeError) => return ⟨x, none, true, none, cells⟩
  | _ => none

theorem ownBig_at (layout : Layout) (s : Store) (x : Int) (i : Nat) :
    ownBig (heap layout s x) i = some (number x (s i)) := by
  rw [ownBig, data_at]
  rfl'

theorem cells_at (layout : Layout) (s : Store) (x : Int) (indices : List Nat) :
    indices.mapM (ownBig (heap layout s x)) = some ((indices.map s).map (number x)) := by
  induction indices with
  | nil => rfl
  | cons i rest ih => simp only [List.mapM_cons, ownBig_at, ih, List.map_cons]; rfl

theorem observe_actual (layout : Layout) (r : Run (Option Linear)) (x : Int)
    (indices : List Nat) :
    observe x indices (r.actual layout optional x) = some ((summarize r indices).atInput x) := by
  simp only [observe, Run.actual, cells_at, summarize]
  cases r.result with
  | ok => rfl
  | error e => cases e <;> rfl

def quantity (o : Observation) : Expr Nat → Int
  | .input => o.input
  | .arg => 0
  | .lit v => v
  | .read i => o.cells[i]?.getD 0
  | .add a b => quantity o a + quantity o b
  | .sub a b => quantity o a - quantity o b
  | .scale k a => k * quantity o a

def Summary.expand (s : Summary) : Expr Nat → Linear
  | .input => input
  | .arg => constant 0
  | .lit v => constant v
  | .read i => s.cells[i]?.getD (constant 0)
  | .add a b => (s.expand a).add (s.expand b)
  | .sub a b => (s.expand a).sub (s.expand b)
  | .scale k a => (s.expand a).scale k

theorem quantity_at (s : Summary) (x : Int) (e : Expr Nat) :
    quantity (s.atInput x) e = number x (s.expand e) := by
  induction e with
  | read i =>
    simp only [quantity, Summary.expand, Summary.atInput, List.getElem?_map]
    cases s.cells[i]? <;> simp
  | _ => simp_all [quantity, Summary.expand, Summary.atInput]

inductive Clause where
  | threw (expected : Bool)
  | result (expected : Option (Expr Nat))
  | reason (expected : Option (Expr Nat))
  | equal (l r : Expr Nat)
  deriving DecidableEq, Repr

def Clause.holds (o : Observation) : Clause → Bool
  | .threw b => decide (o.threw = b)
  | .result e => decide (o.result = e.map (quantity o))
  | .reason e => decide (o.reason = e.map (quantity o))
  | .equal l r => decide (quantity o l = quantity o r)

theorem optional_agree {a b : Option Linear}
    (atZero : optional 0 a = optional 0 b) (atOne : optional 1 a = optional 1 b) : a = b := by
  cases a <;> cases b <;> simp_all [optional]
  exact Linear.agree atZero atOne

theorem eval_option (s : Summary) (x : Int) (e : Option (Expr Nat)) :
    e.map (quantity (s.atInput x)) = optional x (e.map s.expand) := by
  cases e <;> simp [quantity_at, optional]

theorem Clause.all (s : Summary) (clause : Clause)
    (atZero : clause.holds (s.atInput 0) = true)
    (atOne : clause.holds (s.atInput 1) = true) (x : Int) :
    clause.holds (s.atInput x) = true := by
  cases clause with
  | threw b => exact atZero
  | equal l r =>
    simp only [holds, decide_eq_true_eq, quantity_at] at *
    rw [Linear.agree atZero atOne]
  | result e | reason e =>
    simp only [holds, decide_eq_true_eq, eval_option] at *
    simp only [Summary.atInput] at *
    rw [optional_agree atZero atOne]

structure File where
  name : Ident
  input : Ident
  bindings : List (Ident × Place)
  program : Program
  watched : List (Ident × Nat)
  spec : List Clause
  deriving DecidableEq

def File.indices (f : File) := f.watched.map Prod.snd
def File.summary (f : File) := summarize f.program.symbolic f.indices
def File.observation (f : File) (x : Int) := f.summary.atInput x
def File.holds (f : File) (o : Observation) := f.spec.all (Clause.holds o)
def File.counterexample (f : File) : Option Observation :=
  [f.observation 0, f.observation 1].find? fun o => !f.holds o
def File.verify (f : File) := f.counterexample.isNone

theorem File.observed (f : File) (x : Int) :
    observe x f.indices (f.program.out x) = some (f.observation x) :=
  observe_actual f.program.code.layout f.program.symbolic x f.indices

theorem File.complete (f : File) (z : f.holds (f.observation 0) = true)
    (o : f.holds (f.observation 1) = true) (x : Int) : f.holds (f.observation x) = true := by
  simp only [holds, List.all_eq_true] at *
  exact fun clause mem => clause.all f.summary (z clause mem) (o clause mem) x

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (f.observation x) = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · intro ok
    exact f.complete (ok _ (by simp)) (ok _ (by simp))
  · intro all o member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact all _

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observation o.input ∧ f.holds o = false := by
  refine ⟨?_, by simpa using List.find?_some hit⟩
  have member := List.mem_of_find?_eq_some hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

end ECMA.Objects.Script
