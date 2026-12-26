import PromiseDeferredMixed
import AsyncRead

namespace ECMA.Promises.Deferred
open AsyncFunctions (Arithmetic Condition)

-- Every argument is evaluated in its own source function's scope,
-- including ignored calls to an already resolved capability. Expressions
-- are total and cannot observe a holder or the internal output promise.
def environment (param : Ident) (x : Int) := Effect.put (fun _ => 0) param x

structure Payload where
  reject : Bool
  value : Arithmetic
  deriving DecidableEq

def Payload.eval (p : Payload) (s : Effect.Store) : Reply :=
  if p.reject then .rejected (p.value.eval s) else .fulfilled (p.value.eval s)

theorem Payload.evaluates (p : Payload) (s : Effect.Store) :
    Effect.Evaluates p.value.names [] s p.value.expr (.ok (.big (p.value.eval s))) :=
  Effect.evaluate_sound (p.value.agrees _ (fun _ h => h))

structure Request where
  side : Side
  payload : Payload
  deriving DecidableEq

def Request.eval (s : Effect.Store) (r : Request) : Signal := ⟨r.side,r.payload.eval s⟩

inductive Statement where
  | call (send : Request)
  | branch (condition : Condition) (yes no : Request)
  deriving DecidableEq

def Statement.eval (s : Effect.Store) : Statement → Signal
  | .call r => r.eval s
  | .branch condition yes no => if condition.eval s then yes.eval s else no.eval s

inductive Contract where
  | snapshots (left right : Payload)
  | winner (value : Arithmetic)
  | aggregate (left right : Arithmetic)
  | rejection (reason : Arithmetic)
  | values (left right : Arithmetic)
  deriving DecidableEq

def Contract.eval (s : Effect.Store) : Contract → Answer
  | .snapshots a b => .snapshots (a.eval s) (b.eval s)
  | .winner v => .winner (v.eval s)
  | .aggregate a b => .aggregate (a.eval s) (b.eval s)
  | .rejection r => .rejection (r.eval s)
  | .values a b => .values (a.eval s) (b.eval s)

theorem Contract.terminates (s : Effect.Store) (post : Contract) :
    post.eval s ≠ .pending := by cases post <;> simp [eval]

structure File where
  name : Ident
  param : Ident
  left : Ident
  right : Ident
  target : Ident
  method : Method
  statements : List Statement
  postParam : Ident
  result : Ident
  post : Contract
  prior : List Statement := []
  deriving DecidableEq

def File.early (f : File) (x : Int) := f.prior.map (Statement.eval (environment f.param x))

def File.late (f : File) (x : Int) := f.statements.map (Statement.eval (environment f.param x))

-- This replay is in reaction order. The actual source execution uses
-- early and late separately and preserves the original chronology.
def File.commands (f : File) (x : Int) := reactionOrder (f.early x) (f.late x)

def File.output (f : File) (x : Int) := expected f.method (history (f.commands x))

def File.required (f : File) (x : Int) := f.post.eval (environment f.postParam x)

def File.judge (f : File) (x : Int) := decide (f.output x = f.required x)

theorem File.judge_iff (f : File) (x : Int) :
    f.judge x = true ↔ Execution f.method (f.commands x) (f.required x) := by
  rw [File.judge,decide_eq_true_eq,execution_iff,eq_comm]
  rfl

theorem File.judge_mixed (f : File) (x : Int) :
    f.judge x = true ↔ MixedExecution f.method (f.early x) (f.late x) (f.required x) := by
  rw [File.judge,decide_eq_true_eq,mixed_execution_iff,eq_comm]
  rfl

theorem File.pending_fails (f : File) (x : Int)
    (stalled : Execution f.method (f.commands x) .pending) :
    f.judge x = false := by
  apply Bool.eq_false_iff.mpr
  intro correct
  have outcome := execution_iff.mp ((f.judge_iff x).mp correct)
  exact f.post.terminates _ (outcome.trans (execution_iff.mp stalled).symm)

end ECMA.Promises.Deferred
