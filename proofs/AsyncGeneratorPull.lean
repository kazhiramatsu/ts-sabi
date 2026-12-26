import AsyncGeneratorWatch

/- One intrinsic next, throw or return call plus Await. A natural
   number records exactly the generator jobs before the caller wakes.
   It is an output of the progress proof, never a fixed cutoff. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects ECMA.AsyncGenerators.Closed Projection
open Generators (Reply Request)
open Promises (Outcome)

def advanceJobs (n : Nat) (s : Option AsyncGenerators.State) :=
  s >>= run {} (List.replicate n .job)

def beginRequest (s : AsyncGenerators.State) (q : Request) : Option AsyncGenerators.State := do
  let (p,t) ← send {} q s
  attach p t

def wake (s : AsyncGenerators.State) : Option (AsyncGenerators.State × Outcome) := do
  let (world,some (0,out)) ← Promises.step {} s.world | none
  return ({s with world},out)

def request (s : AsyncGenerators.State) (q : Request) (n : Nat) :
    Option (AsyncGenerators.State × Outcome) :=
  advanceJobs n (beginRequest s q) >>= wake

section
variable {r : Runtime} {e : Entry} {s : AsyncGenerators.State} {b : Generators.Body}
    {work : Work} {reply : Reply} {after : After} {v : Primitive.Value}
    {k : Option (Outcome → Body)} {q : List Entry}

private theorem bind_identity (s : Option AsyncGenerators.State) :
    s.bind (fun t => some t) = s := by cases s <;> rfl

theorem first_slot (mem : Memory r (e :: q)) : Memory r [e] := by
  refine ⟨mem.promises,mem.cells,?_,List.pairwise_singleton _ _⟩
  intro a hit
  cases List.mem_singleton.mp hit
  exact mem.slots e (.head _)

theorem wake_posted (quiet : s.world.jobs = []) (out : Outcome) :
    wake (posted s out) = some (s,out) := by
  have jobs : (posted s out).world.jobs = [.reaction (.resume 0) out] := by
    simp [posted,queued,quiet]
  rw [wake,Promises.step_resume {} jobs]
  simp only [Option.bind_eq_bind,Option.bind_some]
  obtain ⟨⟨w,next,hist⟩,phase⟩ := s
  change w.jobs = [] at quiet
  obtain ⟨_,_,_,_,_,_⟩ := w
  cases quiet
  rfl

theorem advanceJobs_succ {t : Option AsyncGenerators.State} {n : Nat} :
    advanceJobs (n+1) t = advanceJobs n (t >>= step {}) := by
  cases t <;> simp [advanceJobs,List.replicate_succ,run]

theorem segment_ready (mem : Memory r [e])
    (done : ∀ w, advance work w = some (.ready reply after,w)) (installed : Bool) :
    segment r e work installed =
      some (posted ⟨updated r e reply,after.idle⟩ (Response.mk e reply).outcome) := by
  have slot := mem.slots e (.head _)
  cases installed with
  | true =>
    simp only [segment,drive,done,watched_complete slot,↓reduceIte,Option.bind_eq_bind,
      Option.bind_some]
    rfl
  | false =>
    have result := (complete_safe (slot.complete_eq reply)).2
    simp only [segment,drive,done,slot.complete_eq,Bool.false_eq_true,↓reduceIte,
      Option.bind_eq_bind,Option.bind_some]
    exact attach_settled result.1

theorem segment_wait (mem : Memory r [e]) (quiet : r.world.jobs = [])
    (wait : ∀ w, advance work w = some (.awaiting (.prim v) k,w)) (installed : Bool) :
    (segment r e work installed >>= step {}) =
      segment (clearing (notification r v)) e (.body (continuation v k)) true := by
  let u := watching (notification r v) e
  let phase := pending r.nextRef e [] k
  have ready : segment r e work installed = some ⟨u,phase⟩ := by
    cases installed with
    | true =>
      obtain ⟨w,resolve,subscribe⟩ := watched_notify mem v
      have ref : (watching r e).nextRef = r.nextRef := rfl
      simp only [segment,drive,wait,ref,resolve,subscribe,↓reduceIte,Option.bind_eq_bind,
        Option.bind_some]
      cases k <;> rfl
    | false =>
      obtain ⟨w,resolve,subscribe⟩ := mem.schedule v
      have active : (notification r v).world.promises e.pair.promise = some (.pending []) :=
        ((mem.notified v).slots e (.head _)).pending
      have link : attach e.pair.promise ⟨notification r v,phase⟩ = some ⟨u,phase⟩ :=
        attach_pending active
      simp only [segment,drive,wait,resolve,subscribe,Bool.false_eq_true,↓reduceIte,
        Option.bind_eq_bind,Option.bind_some]
      cases k <;> exact link
  have jobs : u.world.jobs = [.reaction (.resume r.nextRef) (.ok (.prim v))] := by
    change r.world.jobs ++ _ = _
    rw [quiet,List.nil_append]
  rw [ready,Option.bind_eq_bind,Option.bind_some,step,Promises.step_resume {} (s := u.world) jobs]
  cases k <;> simp only [phase,pending,deliver,Option.bind_eq_bind,Option.bind_some,↓reduceIte,
    segment,continuation,bind_identity] <;> rfl

def Finishes (r : Runtime) (e : Entry) (q : List Entry) (work : Work) (installed : Bool)
    (sync : Generators.Body) : Prop :=
  ∃ n next answer after u, Memory u (e :: q) ∧ u.world.jobs = [] ∧ u.history = r.history ∧
    advanceJobs n (segment r e work installed) =
      some (posted ⟨updated u e answer,after.idle⟩ (Response.mk e answer).outcome) ∧
    Rest after next ∧ ∀ h, (Generators.advance sync h).map Generators.Segment.step =
      some ⟨next,h,answer,[]⟩

theorem finishes_ready {next : Generators.State} (mem : Memory r (e :: q)) (quiet : r.world.jobs = [])
    (done : ∀ w, advance work w = some (.ready reply after,w)) (installed : Bool)
    (rest : Rest after next)
    (sync : ∀ h, (Generators.advance b h).map Generators.Segment.step = some ⟨next,h,reply,[]⟩) :
    Finishes r e q work installed b :=
  ⟨0,next,reply,after,r,mem,quiet,rfl,by rw [segment_ready (first_slot mem) done]; rfl,rest,sync⟩

theorem finishes_wait (mem : Memory r (e :: q)) (quiet : r.world.jobs = [])
    (wait : ∀ w, advance work w = some (.awaiting (.prim v) k,w)) (installed : Bool)
    (success : Finishes (clearing (notification r v)) e q (.body (continuation v k)) true b) :
    Finishes r e q work installed b := by
  obtain ⟨n,next,answer,after,u,good,idle,hist,run,rest,sync⟩ := success
  exact ⟨n+1,next,answer,after,u,good,idle,hist,
    by rw [advanceJobs_succ,segment_wait (first_slot mem) quiet wait]; exact run,
    rest,sync⟩

theorem aligned_finishes {a : Body} (mem : Memory r (e :: q)) (quiet : r.world.jobs = [])
    (installed : Bool) (aligned : Aligned a b) : Finishes r e q (.body a) installed b := by
  induction aligned generalizing r installed with
  | finish => exact finishes_ready mem quiet (fun _ => rfl) installed .done (fun _ => rfl)
  | pause all => exact finishes_ready mem quiet (fun _ => rfl) installed (.suspended all) (fun _ => rfl)
  | @wait k b v _ ih =>
    exact finishes_wait (k := some k) (v := v) mem quiet (fun _ => rfl) installed
      (ih (mem.notified v).clear rfl true)

theorem work_finishes (mem : Memory r (e :: q)) (quiet : r.world.jobs = [])
    (ok : Projection.Matches work b) : Finishes r e q work false b := by
  cases ok with
  | body aligned => exact aligned_finishes mem quiet false aligned
  | @ret v =>
    exact finishes_wait (k := none) (v := v) mem quiet (fun _ => rfl) false
      (aligned_finishes (mem.notified v).clear rfl true .finish)

end
end ECMA.AsyncGenerators.Consumer
