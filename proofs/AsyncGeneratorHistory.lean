import AsyncGeneratorResults

/- The synchronous state represents the completed prefix. While an
   asynchronous request awaits a primitive, its continuation corresponds
   to entering that request in this same state. Appending further queued
   requests cannot change which continuation will run next. -/
namespace ECMA.AsyncGenerators.Projection
open Objects ECMA.AsyncGenerators.Closed
open Generators (Request Reply History Resumes)

def baseHeap : Heap := fun _ => {}

structure Path (root sync : Generators.State) (r : Runtime) : Prop where
  idle : sync ≠ .executing
  history : History baseHeap root (r.history.map (fun x => x.entry.request))
    (r.history.map Response.reply) sync

inductive PhaseMatch : Phase → List Promises.Job → Generators.State → Prop where
  | start (body : Aligned a b) : PhaseMatch (.suspendedStart a) [] (.suspendedStart b)
  | suspended (all : ∀ q, BasicRequest q → Aligned (k (input q)) (g q)) :
      PhaseMatch (.suspendedYield k) [] (.suspendedYield g)
  | done : PhaseMatch .completed [] .completed
  | executing (ok : Aligned (k (.ok (.prim v))) (entered sync e.request)) :
      PhaseMatch (.executing tag k e q) [.reaction (.resume tag) (.ok (.prim v))] sync
  | returning (ok : Aligned (.finish (.returned (.prim v))) (entered sync e.request)) :
      PhaseMatch (.awaitingReturn tag e q) [.reaction (.resume tag) (.ok (.prim v))] sync

structure Projected (root : Generators.State) (s : AsyncGenerators.State) : Prop where
  results : Results s.toRuntime s.phase.queue
  path : ∃ sync, Path root sync s.toRuntime ∧ PhaseMatch s.phase s.world.jobs sync

section
variable {root sync next : Generators.State} {r : Runtime} {q : List Entry} {e : Entry}
    {after : After} {reply : Reply} {t : AsyncGenerators.State} {work : Work}

theorem Rest.idle (ok : Rest after sync) : sync ≠ .executing := by
  cases ok <;> nofun

theorem Rest.matched (ok : Rest after sync) : PhaseMatch after.idle [] sync := by
  cases ok with
  | done => exact .done
  | suspended all => exact .suspended all

private theorem extend {h : Heap} {rs : List Reply} {qs : List Request} {req : Request}
    (past : History h root qs rs sync) (idle : sync ≠ .executing)
    (step : Resumes sync req h ⟨next,h,reply,[]⟩) :
    History h root (qs ++ [req]) (rs ++ [reply]) next := by
  induction past with
  | done => exact .ask step (step.valid idle) .done
  | ask earlier valid _ ih => exact .ask earlier valid (ih idle step)

theorem Path.record (path : Path root sync r) (rest : Rest after next)
    (advanced : (Generators.advance (entered sync e.request) baseHeap).map Generators.Segment.step =
      some ⟨next,baseHeap,reply,[]⟩) :
    Path root next (updated r e reply) := by
  have ran := Generators.resume_iff.mp ((entered_eq path.idle _ _).trans advanced)
  refine ⟨rest.idle,?_⟩
  change History baseHeap root
    ((r.history ++ [Response.mk e reply]).map (fun x => x.entry.request))
    ((r.history ++ [Response.mk e reply]).map Response.reply) next
  rw [List.map_append,List.map_append]
  exact extend path.history path.idle ran

theorem Path.notified (path : Path root sync r) (v : Primitive.Value) :
    Path root sync (notification r v) := ⟨path.idle,path.history⟩

theorem Path.reserved (path : Path root sync r) :
    Path root sync (Closed.reserved r) := ⟨path.idle,path.history⟩

theorem Path.clear (path : Path root sync r) :
    Path root sync (clearing r) := ⟨path.idle,path.history⟩

private theorem wait_match {k : Option (Promises.Outcome → Body)} {v : Primitive.Value}
    (path : Path root sync r) (out : Results r (e :: q))
    (mem : Memory r (e :: q)) (empty : r.world.jobs = [])
    (advanced : advance work r.world = some (.awaiting (.prim v) k,r.world))
    (ok : Aligned (continuation v k) (entered sync e.request))
    (ran : drive {} e work r q = some t) :
    Projected root t := by
  obtain ⟨w,resolve,subscribe⟩ := mem.schedule v
  rw [drive,advanced] at ran
  simp only [Option.bind_eq_bind,Option.bind_some,resolve,subscribe] at ran
  have jobs : (notification r v).world.jobs =
      [.reaction (.resume r.nextRef) (.ok (.prim v))] := by
    change r.world.jobs ++ _ = _
    rw [empty,List.nil_append]
  cases k with
  | none =>
    cases ran
    refine ⟨out.notified v,sync,path.notified v,?_⟩
    change PhaseMatch _ (notification r v).world.jobs _
    rw [jobs]
    exact .returning ok
  | some k =>
    cases ran
    refine ⟨out.notified v,sync,path.notified v,?_⟩
    change PhaseMatch _ (notification r v).world.jobs _
    rw [jobs]
    exact .executing ok

theorem drive_match (path : Path root sync r) (out : Results r (e :: q))
    (mem : Memory r (e :: q)) (empty : r.world.jobs = [])
    (linked : Matches work (entered sync e.request))
    (ran : drive {} e work r q = some t) :
    Projected root t := by
  induction q generalizing sync r e work with
  | nil =>
    obtain ⟨boundary,advanced,matchBody⟩ := linked.boundary r.world
    cases matchBody with
    | waiting ok => exact wait_match path out mem empty advanced ok ran
    | @ready next reply after done rest =>
      rw [drive,advanced] at ran
      simp only [Option.bind_eq_bind,Option.bind_some,(mem.slots e (.head _)).complete_eq] at ran
      cases ran
      have idle : after.idle.queue = [] := by cases after <;> rfl
      refine ⟨?_,next,path.record rest (done baseHeap),?_⟩
      · change Results (updated r e reply) after.idle.queue
        rw [idle]
        exact out.respond mem reply
      · change PhaseMatch after.idle (updated r e reply).world.jobs _
        have quiet : (updated r e reply).world.jobs = [] := by cases reply <;> exact empty
        rw [quiet]
        exact rest.matched
  | cons head tail ih =>
    obtain ⟨boundary,advanced,matchBody⟩ := linked.boundary r.world
    cases matchBody with
    | waiting ok => exact wait_match path out mem empty advanced ok ran
    | @ready next reply after done rest =>
      rw [drive,advanced] at ran
      simp only [Option.bind_eq_bind,Option.bind_some,(mem.slots e (.head _)).complete_eq] at ran
      have quiet : (updated r e reply).world.jobs = [] := by cases reply <;> exact empty
      exact ih (path.record rest (done baseHeap)) (out.respond mem reply) (mem.responded reply)
        quiet (rest.resume (mem.slots head (.tail _ (.head _))).basic) ran

end
end ECMA.AsyncGenerators.Projection
