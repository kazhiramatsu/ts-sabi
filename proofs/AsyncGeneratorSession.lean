import AsyncGeneratorPull

/- At a consumer suspension boundary no second request is in flight.
   The generator and caller share the promise table, heap and FIFO job
   queue. A list of reserved slots keeps the outer async function's
   promise open throughout the loop. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects ECMA.AsyncGenerators.Closed Projection
open Generators (Request Reply)
open Promises (Outcome)

inductive Standing : Phase → Generators.State → Prop
  | start (aligned : Aligned a b) : Standing (.suspendedStart a) (.suspendedStart b)
  | later (ok : Rest after sync) : Standing after.idle sync

structure Session (reservedSlots : List Entry) (s : AsyncGenerators.State)
    (sync : Generators.State) : Prop where
  memory : Memory s.toRuntime reservedSlots
  quiet : s.world.jobs = []
  aligned : Standing s.phase sync

def Describes (h : Heap) : Outcome → Reply → Prop
  | .ok (.ref p), .ok it => h p = iteratorObject it
  | .error reason, .error e => reason = e
  | _, _ => False

structure Answer (s t : AsyncGenerators.State) (req : Request) (n : Nat)
    (out : Outcome) (reply : Reply) : Prop where
  ran : request s req n = some (t,out)
  recorded : t.history = s.history ++ [⟨inserted s.toRuntime req,reply⟩]
  settled : t.world.promises s.nextRef = some (.settled out)
  closed : t.world.cells s.world.next = some (s.nextRef,true)
  describes : Describes t.world.heap out reply

section
variable {r : Runtime} {e : Entry} {q : List Entry} {s t : AsyncGenerators.State}
    {sync next : Generators.State} {req : Request} {reply : Reply}

theorem rotate (mem : Memory r (q ++ [e])) : Memory r (e :: q) := by
  obtain ⟨tail,_,older⟩ := List.pairwise_append.mp mem.distinct
  refine ⟨mem.promises,mem.cells,?_,List.pairwise_cons.mpr ⟨?_,tail⟩⟩
  · intro x hit
    apply mem.slots
    simpa [or_comm] using hit
  · exact fun x hx => (older x hx e (.head _)).symm

theorem Standing.idle {phase : Phase} (ok : Standing phase sync) : sync ≠ .executing := by
  cases ok with
  | start => nofun
  | later rest => exact rest.idle

theorem Session.begin_eq (active : Session q s sync) (req : Request) :
    beginRequest s req =
      (enqueue {} s.phase (inserted s.toRuntime req) (reserved s.toRuntime) >>=
        attach s.nextRef) := by
  rw [beginRequest,send,active.memory.create]
  simp only [Option.bind_eq_bind,Option.bind_some]
  change ((do some (s.nextRef, ← enqueue {} s.phase (inserted s.toRuntime req)
      (reserved s.toRuntime))).bind fun (p,t) => attach p t) = _
  cases enqueue {} s.phase (inserted s.toRuntime req) (reserved s.toRuntime) <;> rfl

theorem Session.begin_work (active : Session q s sync) (basic : BasicRequest req) :
    ∃ work, Projection.Matches work (entered sync req) ∧
      beginRequest s req = segment (reserved s.toRuntime) (inserted s.toRuntime req) work false := by
  rw [active.begin_eq]
  have aligned := active.aligned
  generalize s.phase = phase at aligned ⊢
  cases aligned with
  | start ok => exact ⟨_,matches_initial ok basic,rfl⟩
  | @later after _ ok =>
    refine ⟨_,ok.resume basic,?_⟩
    cases after <;> rfl

theorem answer_description (r : Runtime) (e : Entry) (reply : Reply) :
    Describes (updated r e reply).world.heap (Response.mk e reply).outcome reply := by
  cases reply with
  | ok it => exact put_here _ _ _
  | error => rfl

theorem Session.total (active : Session q s sync) (basic : BasicRequest req) :
    ∃ n t next out reply, Session q t next ∧ Answer s t req n out reply ∧
      ∀ h, Generators.resume sync req h = some ⟨next,h,reply,[]⟩ := by
  obtain ⟨work,matched,started⟩ := active.begin_work basic
  have good := rotate (active.memory.reserve basic)
  obtain ⟨n,next,answer,after,u,mem,quiet,hist,run,rest,advanced⟩ :=
    work_finishes good active.quiet matched
  let e := inserted s.toRuntime req
  let t : AsyncGenerators.State := ⟨updated u e answer,after.idle⟩
  have stopped : t.world.jobs = [] := by cases answer <;> exact quiet
  have delivered := (complete_safe ((mem.slots e (.head _)).complete_eq answer)).2
  refine ⟨n,t,next,(Response.mk e answer).outcome,answer,
    ⟨mem.responded answer,stopped,.later rest⟩,?_,?_⟩
  · refine ⟨?_,?_,delivered.1,delivered.2,answer_description _ _ _⟩
    · rw [request,started,run,Option.bind_eq_bind,Option.bind_some]
      exact wake_posted stopped _
    · change u.history ++ _ = _
      rw [hist]
      rfl
  · intro h
    rw [entered_eq active.aligned.idle,advanced]

theorem Session.replay (active : Session q s sync) (basic : BasicRequest req)
    (expected : Generators.resume sync req baseHeap = some ⟨next,baseHeap,reply,[]⟩) :
    ∃ n t out, Session q t next ∧ Answer s t req n out reply := by
  obtain ⟨n,t,_,out,_,later,answer,ran⟩ := active.total basic
  cases Option.some.inj ((ran baseHeap).symm.trans expected)
  exact ⟨n,t,out,later,answer⟩

end
end ECMA.AsyncGenerators.Consumer
