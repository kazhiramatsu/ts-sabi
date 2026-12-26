import ForAwaitRead

/- A closed async iterable, consumed by a loop with no path back to
   its head. The item and closing promises are built synchronously in
   the enclosing async function, before acquiring the iterator. Each
   method and the loop body can update a shared lexical binding. A catch
   may recover from a bigint exception or throw a new bigint reason. -/
namespace ECMA.AsyncIteration
open Objects
open AsyncFunctions (Arithmetic Condition)

def xName := Source.letters "x"
def logName := Source.letters "log"
def yName := Source.letters "y"
def eName := Source.letters "e"

def input (x : Int) := Effect.put (fun _ => 0) xName x
def locals (x log : Int) := Effect.put (input x) logName log
def visiting (x log y : Int) := Effect.put (locals x log) yName y
def catching (x log e : Int) := Effect.put (locals x log) eName e

inductive Pull where
  | item (value : Arithmetic)
  | done (value : Arithmetic)
  | reject (reason : Arithmetic)
  deriving DecidableEq

inductive Closing where
  | done (value : Arithmetic)
  | reject (reason : Arithmetic)
  deriving DecidableEq

inductive Decision where
  | leave
  | ret (n : Int)
  | raise (n : Int)
  deriving DecidableEq

inductive Transfer where
  | leave
  | ret (value : Arithmetic)
  | raise (reason : Arithmetic)
  | branch (test : Condition) (yes no : Transfer)
  deriving DecidableEq

def Transfer.eval (env : Effect.Store) : Transfer → Decision
  | .leave => .leave
  | .ret value => .ret (value.eval env)
  | .raise reason => .raise (reason.eval env)
  | .branch test yes no => if test.eval env then yes.eval env else no.eval env

structure Program where
  initial : Arithmetic
  pull : Pull
  closing : Closing
  acquireWrite : Arithmetic
  nextWrite : Arithmetic
  closeWrite : Arithmetic
  bodyWrite : Arithmetic
  transfer : Transfer
  rethrow : Bool
  handler : Arithmetic
  fallback : Arithmetic
  deriving DecidableEq

structure Reply where
  rejected : Bool
  value : Int
  deriving DecidableEq

def Reply.status (r : Reply) : Promises.Status :=
  if r.rejected then .rejected (.thrown (.big r.value)) else .fulfilled (.big r.value)

def Program.seed (p : Program) (x : Int) := locals x (p.initial.eval (input x))
def Program.acquired (p : Program) (x : Int) := p.acquireWrite.eval (p.seed x)
def Program.pulled (p : Program) (x : Int) := p.nextWrite.eval (locals x (p.acquired x))
def Program.visited (p : Program) (x y : Int) := p.bodyWrite.eval (visiting x (p.pulled x) y)
def Program.closed (p : Program) (x y : Int) := p.closeWrite.eval (locals x (p.visited x y))
def Program.choice (p : Program) (x log y : Int) := p.transfer.eval (visiting x log y)
def Program.decided (p : Program) (x y : Int) := p.choice x (p.visited x y) y

def Program.caught (p : Program) (x log reason : Int) : Reply :=
  ⟨p.rethrow,p.handler.eval (catching x log reason)⟩
def Program.after (p : Program) (x log : Int) : Reply :=
  ⟨false,p.fallback.eval (locals x log)⟩

-- A throw already in flight outranks a rejection from return().
-- A rejected close overrides a break or an ordinary return, while
-- keeping the writes performed before that rejection was observed.
def Program.resolveClose (p : Program) (x log : Int) (action : Decision) : Reply :=
  match action,p.closing with
  | .raise n,_ => p.caught x log n
  | _,.reject e => p.caught x log (e.eval (p.seed x))
  | .leave,.done _ => p.after x log
  | .ret n,.done _ => ⟨false,n⟩

def Program.reply (p : Program) (x : Int) : Reply :=
  match p.pull with
  | .done _ => p.after x (p.pulled x)
  | .reject reason => p.caught x (p.pulled x) (reason.eval (p.seed x))
  | .item value =>
    let y := value.eval (p.seed x)
    p.resolveClose x (p.closed x y) (p.decided x y)

def Program.finalLog (p : Program) (x : Int) :=
  match p.pull with
  | .item value => p.closed x (value.eval (p.seed x))
  | .done _ | .reject _ => p.pulled x

def Program.turns (p : Program) :=
  match p.pull with
  | .item _ => 2
  | .done _ | .reject _ => 1

-- An eagerly rejected closing promise must be consumed during this
-- microtask checkpoint. Rejection tracking is otherwise host-dependent.
def Program.handled (p : Program) : Bool :=
  match p.pull,p.closing with
  | .item _,_ | _,.done _ => true
  | _,.reject _ => false

theorem body_throw (p : Program) (x y e : Int)
    (action : p.decided x y = .raise e) :
    p.resolveClose x (p.closed x y) (p.decided x y) = p.caught x (p.closed x y) e := by
  rw [action]
  rfl

theorem close_rejection (p : Program) (x y : Int) (e : Arithmetic)
    (rejected : p.closing = .reject e)
    (ordinary : ∀ reason, p.decided x y ≠ .raise reason) :
    p.resolveClose x (p.closed x y) (p.decided x y) =
      p.caught x (p.closed x y) (e.eval (p.seed x)) := by
  cases h : p.decided x y with
  | leave | ret => simp [Program.resolveClose,rejected]
  | raise n => exact (ordinary n h).elim

theorem rejected_pull (p : Program) (x : Int) (e : Arithmetic) (bad : p.pull = .reject e) :
    p.reply x = p.caught x (p.pulled x) (e.eval (p.seed x)) ∧
    p.finalLog x = p.pulled x ∧ p.turns = 1 := by
  simp [Program.reply,Program.finalLog,Program.turns,bad]

theorem done_pull (p : Program) (x : Int) (e : Arithmetic) (done : p.pull = .done e) :
    p.reply x = p.after x (p.pulled x) ∧ p.finalLog x = p.pulled x ∧ p.turns = 1 := by
  simp [Program.reply,Program.finalLog,Program.turns,done]

theorem returned_value (p : Program) (x y v : Int) (done : Arithmetic)
    (normal : p.closing = .done done) (action : p.decided x y = .ret v) :
    p.resolveClose x (p.closed x y) (p.decided x y) = ⟨false,v⟩ := by
  simp [Program.resolveClose,action,normal]

end ECMA.AsyncIteration
