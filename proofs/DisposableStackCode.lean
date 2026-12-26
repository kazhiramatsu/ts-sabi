import DisposableStackLaws
import AsyncUsingLaws

/- A closed function registers a literal via use and a bigint via adopt.
   A move transfers them to a second handle. Its deferred callback
   reenters disposal before writing to the shared lexical binding.
   Both old and new handle states are read by the source. Methods may
   write, throw a bigint and, on async stacks, return an immediately
   settled native promise. The deferred callback awaits reentry. -/
namespace ECMA.DisposableStacks
open Objects
open Resources (Hint Method Code)
open AsyncFunctions (Arithmetic)
open AsyncIteration (Reply input locals catching)
open AsyncUsing (Handler combined)

def valueName := Source.letters "value"
def bound (x log n : Int) := Effect.put (locals x log) valueName n

structure Program where
  initial : Arithmetic
  kind : Method
  resource : Code
  capture : Arithmetic
  adopted : Code
  deferred : Arithmetic
  both : Handler
  single : Handler
  fallback : Arithmetic
  deriving DecidableEq

def Program.mode (p : Program) := if p.kind == .sync then Hint.sync else .async

def Program.before (p : Program) (x : Int) := p.initial.eval (input x)
def Program.captured (p : Program) (x : Int) := p.capture.eval (locals x (p.before x))
def Program.afterDefer (p : Program) (x : Int) := p.deferred.eval (locals x (p.before x))
def Program.afterAdopt (p : Program) (x : Int) :=
  p.adopted.write.eval (bound x (p.afterDefer x) (p.captured x))
def Program.afterUse (p : Program) (x : Int) :=
  p.resource.write.eval (locals x (p.afterAdopt x))
def Program.adoptFault (p : Program) (x : Int) :=
  p.adopted.fault.map fun e => e.eval (bound x (p.afterAdopt x) (p.captured x))
def Program.useFault (p : Program) (x : Int) :=
  p.resource.fault.map fun e => e.eval (locals x (p.afterUse x))

def Program.reply (p : Program) (x : Int) : Reply :=
  match p.useFault x,p.adoptFault x with
  | some a,some b => p.both.eval (combined x (p.afterUse x) a b)
  | some e,none | none,some e => p.single.eval (catching x (p.afterUse x) e)
  | none,none => ⟨false,p.fallback.eval (locals x (p.afterUse x))⟩

def Program.ok (p : Program) := p.adopted.fault.isNone && p.resource.fault.isNone

-- Async: one await inside defer, one for each of three callbacks, one
-- for the enclosing call, plus the final idempotent call on success.
def Program.turns (p : Program) :=
  if p.mode == .sync then 0 else if p.ok then 6 else 5

theorem both_throw (p : Program) (x a b : Int)
    (late : p.useFault x = some a) (early : p.adoptFault x = some b) :
    p.reply x = p.both.eval (combined x (p.afterUse x) a b) := by
  simp [Program.reply,late,early]

theorem clean (p : Program) (x : Int) (ok : p.ok) :
    p.reply x = ⟨false,p.fallback.eval (locals x (p.afterUse x))⟩ := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp ok
  simp [Program.reply,Program.adoptFault,Program.useFault,Option.isNone_iff_eq_none.mp h,
    Option.isNone_iff_eq_none.mp g]

namespace Model
open AsyncIteration.Model (cell)

abbrev Handles := Store Code

def heap (p : Program) (x : Int) :=
  (Resources.Literal.object p.kind p.resource).layout 0
    (Objects.put (fun _ => {}) 16 (cell (p.before x)))

def earlier (p : Program) (x : Int) : Entries Code :=
  [.resource ⟨7,7,cleanupKind p.mode,.adopt (.big (p.captured x)) p.adopted⟩,
   .resource ⟨4,5,p.kind,.method p.resource⟩]

def entries (p : Program) (x : Int) : Entries Code :=
  .resource ⟨8,8,cleanupKind p.mode,.defer ⟨p.deferred,none⟩⟩ :: earlier p x

def prepared (p : Program) (x : Int) : Handles :=
  put (put empty 30 ⟨p.mode,none⟩) 31 ⟨p.mode,some (entries p x)⟩

def marked (p : Program) : Handles := put (put empty 30 ⟨p.mode,none⟩) 31 ⟨p.mode,none⟩

-- Stack identities 30 and 31, adopted and deferred callbacks 7 and 8.
-- Freshness and property checks are performed before script execution.
-- Only these data-property literals enter the closed program.
def prepare (p : Program) (x : Int) : Option (Handles × Heap) := do
  let s ← create (empty : Handles) p.mode 30
  let used ← useResource s p.mode 30 Resources.symbols AsyncUsing.Model.lookup
    (fun _ => p.resource) (.ref 4) (heap p x)
  let .ok (t,.ref 4) := used.result | none
  let .ok (u,_) := adopt t p.mode 30 (· == 7) (fun _ => p.adopted)
    (.big (p.captured x)) (.ref 7) | none
  let .ok (v,.ref 31) ← move u p.mode 30 31 | none
  -- The guard's exceptional arm is unreachable by setup below.
  let .ok true := disposed v p.mode 30 | none
  let .ok false := disposed v p.mode 31 | none
  let .ok (w,.prim .undef) := defer v p.mode 31 (· == 8)
    (fun _ => ⟨p.deferred,none⟩) (.ref 8) | none
  return (w,used.heap)

theorem prepared_at (p : Program) (x : Int) :
    (prepared p x) 30 = some ⟨p.mode,none⟩ ∧
    (prepared p x) 31 = some ⟨p.mode,some (entries p x)⟩ := ⟨rfl,rfl⟩

theorem flags (p : Program) (x : Int) :
    disposed (prepared p x) p.mode 30 = .ok true ∧
    disposed (prepared p x) p.mode 31 = .ok false :=
  ⟨(inactive (prepared_at p x).1).2.1,(active (prepared_at p x).2).2.1⟩

theorem setup (p : Program) (x : Int) :
    prepare p x = some (prepared p x,heap p x) := by
  let initial : Handles := put empty 30 ⟨p.mode,some []⟩
  let used := put initial 30 ⟨p.mode,some [.resource ⟨4,5,p.kind,.method p.resource⟩]⟩
  let adopted := put used 30 ⟨p.mode,some (earlier p x)⟩
  let final := put (moved adopted p.mode 30 31 (earlier p x)) 31 ⟨p.mode,some (entries p x)⟩
  have ran : prepare p x = some (final,heap p x) := by
    rcases p with ⟨_,kind,_,_,_,_,_,_,_⟩
    cases kind <;> rfl'
  rw [ran]
  congr 2
  funext q
  by_cases eq : q = 31 <;> by_cases old : q = 30 <;>
    simp [prepared,final,moved,adopted,used,initial,put,eq,old]

theorem ready (p : Program) (x : Int) :
    beginDispose (prepared p x) p.mode 31 = .ok (marked p,entries p x) := by
  rw [(active (prepared_at p x).2).2.2]
  congr 2
  funext q
  by_cases eq : q = 31 <;> simp [prepared,marked,put,eq]

theorem recursive (p : Program) :
    disposed (marked p) p.mode 31 = .ok true ∧
    beginDispose (marked p) p.mode 31 = .ok (marked p,[]) := (inactive (put_same _ _ _)).2

end Model
end ECMA.DisposableStacks
