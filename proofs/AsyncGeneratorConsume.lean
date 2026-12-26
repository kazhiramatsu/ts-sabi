import AsyncGeneratorLoop

/- The outer function allocates its promise first. All requests, the
   iterator result objects and the eventual return share that world.
   A parameterless catch may turn any failure into a pure bigint value.
   The consumer never injects a value into next or return. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects Projection
open Generators (Code)
open Generators.Yields (stable summarize)

def boot : Runtime := ⟨{},1,[]⟩
def owner := Closed.inserted boot (.next .undef)
def initial (body : Body) : AsyncGenerators.State := ⟨Closed.reserved boot,.suspendedStart body⟩

def recover (fallback : Option Int) (result : Result) : Result :=
  match fallback,result with
  | some n,.error _ => .ok n
  | _,r => r

def finish (pair : Promises.Resolver) (s : AsyncGenerators.State) (result : Result) :
    Option AsyncGenerators.State := do
  let done ← AsyncFunctions.runSegment {} pair (.finish result.exit)
    {world := s.world, fresh := s.nextRef}
  return {s with world := done.world}

def execute (code : Code) (x : Int) (policy : Policy) (init : Int) (fallback : Option Int)
    (counts : List Nat) : Option AsyncGenerators.State := do
  let (pair,caller) ← AsyncFunctions.allocate {}
  let generator := start (lower x .undef code) (caller.fresh + 1) caller.world
  let (state,result) ← loop policy init generator counts
  finish pair state (recover fallback result)

def output (code : Code) (x : Int) (policy : Policy) (init : Int) (fallback : Option Int) :=
  (evaluate policy init (code.body x .undef)).map (recover fallback)

structure Settled (t : AsyncGenerators.State) (result : Result) : Prop where
  delivered : t.world.promises 1 = some (.settled result.outcome)
  locked : t.world.cells 0 = some (1,true)
  idle : t.phase.queue = []
  quiet : t.world.jobs = []

section
variable {code : Code} {x init : Int} {policy : Policy} {fallback : Option Int}
    {s t u : AsyncGenerators.State} {sync : Generators.State} {ns ms : List Nat}

theorem initial_session (code : Code) (x : Int) :
    Session [owner] (initial (lower x .undef code)) (.suspendedStart (code.body x .undef)) :=
  ⟨(Closed.initial_memory 1).reserve .next,rfl,.start (lower_aligned x .undef code)⟩

theorem execute_eq :
    execute code x policy init fallback ns =
      (do
        let (state,result) ← loop policy init (initial (lower x .undef code)) ns
        finish owner.pair state (recover fallback result)) := rfl

theorem finish_total (active : Session [owner] s sync) (result : Result) :
    ∃ t, finish owner.pair s result = some t ∧ Settled t result := by
  have openSlot := active.memory.slots owner (.head _)
  have payment : Promises.settle owner.pair.promise result.outcome (s.world.mark owner.pair true) =
      some (Closed.paid s.world owner.pair result.outcome) := by
    rw [Promises.settle_fifo result.outcome (s := s.world.mark owner.pair true) (rs := [])
      openSlot.pending]
    simp only [List.map_nil,List.append_nil]
    rfl
  have forwarded : Promises.forward {} owner.pair (AsyncFunctions.exitOutcome result.exit) s.world =
      some (Closed.paid s.world owner.pair result.outcome) := by
    cases result with
    | ok n =>
      rw [Result.exit,AsyncFunctions.exitOutcome,Promises.forward,Promises.resolve,
        Promises.claim_open _ openSlot.unused]
      exact payment
    | error reason =>
      rw [Result.exit,AsyncFunctions.exitOutcome,Promises.forward,Promises.reject,
        Promises.claim_open _ openSlot.unused]
      exact payment
  have empty : s.phase.queue = [] := by
    have linked := active.aligned
    generalize s.phase = phase at linked ⊢
    cases linked with
    | start => rfl
    | @later after _ => cases after <;> rfl
  refine ⟨{s with world := Closed.paid s.world owner.pair result.outcome},?_,?_⟩
  · simp only [finish,AsyncFunctions.runSegment,forwarded,Option.bind_eq_bind,Option.bind_some]
    rfl
  · exact ⟨Promises.State.putStatus_here (s.world.mark owner.pair true) owner.pair.promise
      (.settled result.outcome),Promises.State.mark_here s.world owner.pair true,empty,active.quiet⟩

theorem execute_unique (left : execute code x policy init fallback ns = some t)
    (right : execute code x policy init fallback ms = some u) : ns = ms ∧ t = u := by
  rw [execute_eq] at left right
  obtain ⟨⟨_,_⟩,l,lh⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨⟨_,_⟩,r,rh⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨rfl,rfl,rfl⟩ := loop_unique l r
  exact ⟨rfl,Option.some.inj (lh.symm.trans rh)⟩

theorem execute_total (stableCode : stable (Yields.erase code) = true) (x : Int)
    (policy : Policy) (init : Int) (fallback : Option Int) :
    ∃ ns t result, execute code x policy init fallback ns = some t ∧
      output code x policy init fallback = some result ∧ Settled t result := by
  have bounded := (summarize stableCode x .undef).upper
  rw [Yields.projection_erased] at bounded
  obtain ⟨counts,state,_,result,later,ran,projected⟩ :=
    loop_total bounded (initial_session code x) rfl policy init
  obtain ⟨t,done,settled⟩ := finish_total later (recover fallback result)
  refine ⟨counts,t,_,?_,by rw [output,projected]; rfl,settled⟩
  rw [execute_eq,ran]
  exact done

theorem execute_exact (stableCode : stable (Yields.erase code) = true)
    (ran : execute code x policy init fallback ns = some t) :
    ∃ result, output code x policy init fallback = some result ∧ Settled t result := by
  obtain ⟨_,_,result,canonical,outcome,final⟩ := execute_total stableCode x policy init fallback
  obtain ⟨_,rfl⟩ := execute_unique ran canonical
  exact ⟨result,outcome,final⟩

end
end ECMA.AsyncGenerators.Consumer
