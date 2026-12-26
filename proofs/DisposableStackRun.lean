import DisposableStackExecution

namespace ECMA.DisposableStacks.Model

open Objects
open AsyncIteration.Model (observe host Report)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000

theorem total (p : Program) (x : Int) :
    completed p x = some (finished p x (p.reply x)) := by
  rw [completed,run]
  rcases p with ⟨_,kind,⟨_,a⟩,_,⟨_,b⟩,_,⟨both,_⟩,⟨one,_⟩,_⟩
  cases a with
  | none =>
    cases b with
    | none => cases kind <;> rfl'
    | some => cases kind <;> cases one <;> rfl'
  | some =>
    cases b with
    | none => cases kind <;> cases one <;> rfl'
    | some => cases kind <;> cases both <;> rfl'

theorem execution (p : Program) (x : Int) :
    ∃ target t seen, execute p x p.turns = some (target,t) ∧
      AsyncIteration.Model.observe (target,t) = finished p x (p.reply x) ∧ seen.length = p.turns ∧
      Promises.QueueTrace host (initial (heap p x)).world seen t.world := by
  obtain ⟨⟨target,t⟩,ran,exactResult⟩ := Option.map_eq_some_iff.mp (total p x)
  have done := ran
  rw [run] at done
  obtain ⟨seen,size,trace⟩ := AsyncFunctions.run_trace done
  exact ⟨target,t,seen,ran,exactResult,size,trace⟩

def resumed : Option Int → Promises.Outcome
  | none => .ok .undef
  | some n => .error (.thrown (.big n))

def releasedOutcome (p : Program) (x : Int) : Promises.Outcome :=
  match p.useFault x,p.adoptFault x with
  | some _,some _ => .error (.thrown (.ref 6))
  | some e,none | none,some e => .error (.thrown (.big e))
  | none,none => .ok .undef

def waiting (log : Int) (events : List Objects.Event) (allocated tag : Nat)
    (out : Promises.Outcome) : Report :=
  ⟨some (.pending []),some log,events,allocated,[.reaction (.resume tag) out]⟩

-- Tag 0 belongs to reentry, 1 to releasing defer and 2 to the caller
-- waiting on the whole stack. The two remaining callbacks are therefore
-- delivered on fresh tags 3 and 4 before tag 2 can resume.
theorem reentered (p : Program) (x : Int) (async : p.mode = .async) :
    (execute p x 0).map AsyncIteration.Model.observe = some (waiting (p.before x) started 3 0 (.ok .undef)) ∧
    (execute p x 1).map AsyncIteration.Model.observe = some (waiting (p.afterDefer x) (deferred p x) 3 1 (.ok .undef)) := by
  rw [run,run]
  rcases p with ⟨_,kind,_,_,_,_,_,_,_⟩
  cases kind with
  | sync => contradiction
  | async | fallback => exact ⟨by rfl',by rfl'⟩

theorem after_adopt (p : Program) (x : Int) (async : p.mode = .async) :
    (execute p x 2).map AsyncIteration.Model.observe =
      some (waiting (p.afterAdopt x) (adopted p x) 4 3 (resumed (p.adoptFault x))) := by
  rw [run]
  rcases p with ⟨_,kind,_,_,⟨_,fault⟩,_,_,_,_⟩
  cases kind with
  | sync => contradiction
  | async | fallback => cases fault <;> rfl'

theorem after_use (p : Program) (x : Int) (async : p.mode = .async) :
    (execute p x 3).map AsyncIteration.Model.observe =
      some (waiting (p.afterUse x) (released p x) 5 4 (resumed (p.useFault x))) ∧
    (execute p x 4).map AsyncIteration.Model.observe =
      some (waiting (p.afterUse x) (released p x) 5 2 (releasedOutcome p x)) := by
  rw [run,run]
  rcases p with ⟨_,kind,⟨_,a⟩,_,⟨_,b⟩,_,_,_,_⟩
  cases kind with
  | sync => contradiction
  | async | fallback => cases a <;> cases b <;> exact ⟨by rfl',by rfl'⟩

theorem repeated (p : Program) (x : Int) (async : p.mode = .async) (clean : p.ok) :
    (execute p x 5).map AsyncIteration.Model.observe =
      some (waiting (p.afterUse x) (events p x) 6 5 (.ok .undef)) := by
  rw [run]
  rcases p with ⟨_,kind,⟨_,a⟩,_,⟨_,b⟩,_,_,_,_⟩
  cases kind with
  | sync => contradiction
  | async | fallback => cases a <;> cases b <;> first | contradiction | rfl'

theorem suppressed (p : Program) (x : Int) (a b : AsyncFunctions.Arithmetic)
    (use : p.resource.fault = some a) (adopt : p.adopted.fault = some b) :
    (execute p x p.turns).map (fun (_,t) => t.world.heap 6) =
      some (Resources.suppressedObject 2
        (.big (a.eval (AsyncIteration.locals x (p.afterUse x))))
        (.big (b.eval (bound x (p.afterAdopt x) (p.captured x))))) := by
  rw [run]
  rcases p with ⟨_,kind,⟨_,first⟩,_,⟨_,second⟩,_,⟨throwing,_⟩,_,_⟩
  change first = _ at use
  change second = _ at adopt
  subst first second
  cases kind <;> cases throwing <;> rfl'

end ECMA.DisposableStacks.Model
