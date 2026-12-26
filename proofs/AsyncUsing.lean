import AsyncIterationLaws
import ResourceCode

/- Per-iteration disposal, followed by async iterator close.
   ECMA-262 draft §14.7.5.7 (ForIn/OfBodyEvaluation), §7.5.4
   (DisposeResources), §7.4.15 (AsyncIteratorClose).
   Exactly one resource is yielded. Every body exits on the first
   iteration, and the close method always returns a native promise.
   The intrinsic symbols, SuppressedError and Promise are unchanged.
   All user-supplied errors are bigints. The handler explicitly observes
   both properties of a SuppressedError before returning or throwing. -/
namespace ECMA.AsyncUsing
open Objects
open AsyncFunctions (Arithmetic)
open AsyncIteration (Decision Closing Reply input locals catching)

def newest := Source.letters "newest"
def older := Source.letters "older"

def combined (x log a b : Int) :=
  Effect.put (Effect.put (locals x log) newest a) older b

inductive Transfer where
  | leave
  | ret (value : Arithmetic)
  | raise (reason : Arithmetic)
  deriving DecidableEq

def Transfer.eval (env : Effect.Store) : Transfer → Decision
  | .leave => .leave
  | .ret e => .ret (e.eval env)
  | .raise e => .raise (e.eval env)

structure Handler where
  rethrow : Bool
  body : Arithmetic
  deriving DecidableEq

def Handler.eval (scope : Effect.Store) (h : Handler) : Reply :=
  ⟨h.rethrow,h.body.eval scope⟩

structure Program where
  initial : Arithmetic
  kind : Resources.Method
  resource : Resources.Code
  closing : Closing
  acquireWrite : Arithmetic
  nextWrite : Arithmetic
  closeWrite : Arithmetic
  bodyWrite : Arithmetic
  transfer : Transfer
  both : Handler
  single : Handler
  fallback : Arithmetic
  deriving DecidableEq

def Program.seed (p : Program) (x : Int) := locals x (p.initial.eval (input x))
def Program.acquired (p : Program) (x : Int) := p.acquireWrite.eval (p.seed x)
def Program.pulled (p : Program) (x : Int) := p.nextWrite.eval (locals x (p.acquired x))
def Program.visited (p : Program) (x : Int) := p.bodyWrite.eval (locals x (p.pulled x))
def Program.decided (p : Program) (x : Int) := p.transfer.eval (locals x (p.visited x))
def Program.disposed (p : Program) (x : Int) := p.resource.write.eval (locals x (p.visited x))
def Program.closed (p : Program) (x : Int) := p.closeWrite.eval (locals x (p.disposed x))
def Program.reason (p : Program) (x : Int) :=
  p.resource.fault.map fun e => e.eval (locals x (p.disposed x))
def Program.turns (p : Program) := if p.kind == .sync then 2 else 3

def Program.caught (p : Program) (x e : Int) := p.single.eval (catching x (p.closed x) e)
def Program.suppressed (p : Program) (x a b : Int) :=
  p.both.eval (combined x (p.closed x) a b)

-- The close rejection participates only if disposal and the body
-- completed without a throw. A break reaches the statement following
-- the loop, whereas an earlier return retains its pre-disposal value.
def Program.finish (p : Program) (x : Int) (d : Decision) (fault : Option Int) : Reply :=
  match fault,d,p.closing with
  | some a,.raise b,_ => p.suppressed x a b
  | some a,_,_ => p.caught x a
  | none,.raise b,_ => p.caught x b
  | none,_,.reject e => p.caught x (e.eval (p.seed x))
  | none,.ret n,.done _ => ⟨false,n⟩
  | none,.leave,.done _ => ⟨false,p.fallback.eval (locals x (p.closed x))⟩

def Program.reply (p : Program) (x : Int) := p.finish x (p.decided x) (p.reason x)

def prior : Decision → Resources.Completion Decision
  | .raise n => .error (.single (.thrown (.big n)))
  | other => .ok other

def Program.binding (p : Program) : Resources.Binding Resources.Code :=
  ⟨Resources.receiver 0,Resources.method 0,p.kind,p.resource⟩

def Program.cleanup (p : Program) (x : Int) :=
  Resources.dispose (Resources.handlers x) [.resource p.binding] (p.visited x) (prior (p.decided x))

def error (n : Int) := Abrupt.thrown (.big n)

theorem writes (p : Program) (x : Int) : (p.cleanup x).state = p.disposed x := by
  rcases p with ⟨_,kind,_,_,_,_,_,_,_,_,_,_⟩
  cases kind <;> rfl

theorem disposal (p : Program) (x : Int) :
    (p.cleanup x).out = match p.reason x with
    | none => prior (p.decided x)
    | some e => Resources.fail (prior (p.decided x)) (error e) := by
  rcases p with ⟨_,kind,⟨_,fault⟩,_,_,_,_,_,_,_,_,_⟩
  cases kind <;> cases fault <;> rfl

theorem waits (p : Program) (x : Int) :
    ((p.cleanup x).events.filterMap Resources.Event.awaited).length + 2 = p.turns := by
  rcases p with ⟨_,kind,_,_,_,_,_,_,_,_,_,_⟩
  cases kind <;> rfl

theorem suppressed_order (p : Program) (x a b : Int)
    (body : p.decided x = .raise b) (fault : p.reason x = some a) :
    Resources.errors (p.cleanup x).out = [error a,error b] ∧
    p.reply x = p.suppressed x a b := by
  rw [disposal,fault,body,Program.reply,body,fault]
  exact ⟨rfl,rfl⟩

theorem throw_wins (p : Program) (x b : Int)
    (body : p.decided x = .raise b) (ok : p.reason x = none) :
    p.reply x = p.caught x b := by
  rw [Program.reply,body,ok]
  rfl

theorem disposal_wins (p : Program) (x a : Int)
    (body : ∀ n, p.decided x ≠ .raise n) (fault : p.reason x = some a) :
    p.reply x = p.caught x a := by
  rw [Program.reply,fault]
  cases h : p.decided x with
  | leave | ret => rfl
  | raise n => exact (body n h).elim

theorem close_wins (p : Program) (x : Int) (e : Arithmetic)
    (body : ∀ n, p.decided x ≠ .raise n) (ok : p.reason x = none)
    (close : p.closing = .reject e) : p.reply x = p.caught x (e.eval (p.seed x)) := by
  rw [Program.reply,ok]
  cases h : p.decided x with
  | leave | ret => simp [Program.finish,close]
  | raise n => exact (body n h).elim

end ECMA.AsyncUsing
