import PromiseAdoptionInner

namespace ECMA.PromiseAdoption
open Objects
open Promises (Host Job Outcome)
open PromiseChains (World Space Ready Link promise resolver promise_ne one carry)
open PromiseChains.Finally (chosen)

def Future.prepare (s : World) (f : Future) : Option World := do
  let t ← spawn s f.seed
  match f.inner with
  | none => some t
  | some value => Inner.install t s.next f.seed value

def Future.hosts (s : World) (f : Future) : List Host :=
  let finish := carry f.output.outcome
  match f.inner with
  | none => [carry (.ok (.ref (promise s.next))),finish,finish]
  | some _ => [carry (.ok (.ref (promise (s.next+1)))),finish,finish,finish]

def Future.run (s : World) (f : Future) : Option Report :=
  f.prepare s >>= dispatch (f.hosts s)

section
variable {s t : World} {f : Future} {k : Nat} {tail : List Link}
    {arg : Outcome} {good bad : Option Ref} {fn : Ref}

theorem Future.prepare_appends (ok : f.prepare s = some t) : Promises.Appends s t := by
  obtain ⟨u,created,rest⟩ := Option.bind_eq_some_iff.mp ok
  have before := spawn_appends created
  cases child : f.inner with
  | none =>
    simp [child] at rest
    subst t
    exact before
  | some value =>
    simp only [child] at rest
    exact before.trans (Promises.chain_appends rest)

theorem Future.ran {report : Report} (ok : f.run s = some report) :
    report.seen.length = f.turns ∧ History s report.seen report.last := by
  obtain ⟨t,prepared,steps⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨count,trace⟩ := dispatched steps
  have earlier : History s [] t := .sync (Future.prepare_appends prepared)
  refine ⟨?_,earlier.append trace⟩
  rw [count]
  cases h : f.inner <;> simp [hosts,turns,h]

theorem dispatch_cons {host : Host} {rest : List Host} {j : Job} {jobs : List Job} {out : Report}
    (head : s.jobs = j :: jobs) (step : one host s = some t)
    (finish : dispatch rest t = some out) :
    dispatch (host :: rest) s = some ⟨j :: out.seen,out.last⟩ := by
  simp [dispatch,head,step,finish]

theorem returned_promise (before : Open k tail s)
    (head : s.jobs = [.reaction (.handlers (resolver k) good bad) arg])
    (select : chosen good bad arg = some fn) (seed : Result) :
    ∃ report, (Future.mk seed none).run s = some report ∧ Ready k seed tail report.last := by
  let fresh := promise s.next
  let u := seeded s seed
  have earlier := before.free.above
  have separate : fresh ≠ promise k := promise_ne (by omega)
  have ready : Open k tail u := seeded_open before seed
  have queue : u.jobs = [.reaction (.handlers (resolver k) good bad) arg] :=
    (seeded_jobs s seed).trans head
  have status : u.promises fresh = some (.settled seed.outcome) := seeded_status s seed
  have first := returned_step ready queue select separate (by rw [status]; rfl)
  let returned := returned u k fresh fn arg []
  have frame : Frame k tail returned := returned_frame ready _ _ _ _
  have settled : returned.promises fresh = some (.settled seed.outcome) := status
  have follow : returned.jobs = [.thenable (promise k) fresh 0] := rfl
  obtain ⟨out,later,done⟩ := Follow.finish frame follow settled
  have prepared : (Future.mk seed none).prepare s = some u := by
    simp [Future.prepare,spawned before.free,u]
  refine ⟨⟨.reaction (.handlers (resolver k) good bad) arg :: out.seen,out.last⟩,?_,done⟩
  rw [Future.run,prepared]
  exact dispatch_cons queue first later

theorem returned_chain (before : Open k tail s)
    (head : s.jobs = [.reaction (.handlers (resolver k) good bad) arg])
    (select : chosen good bad arg = some fn) (seed result : Result) :
    ∃ report, (Future.mk seed (some result)).run s = some report ∧
      Ready k result tail report.last := by
  let n := s.next
  let t := seeded s seed
  have ok : Open k tail t := seeded_open before seed
  have seeded : t.promises (promise n) = some (.settled seed.outcome) := seeded_status s seed
  have install := Inner.installed ok.free (show n < t.next from Nat.lt_succ_self _) seeded result
  let u := Inner.attached t n seed
  have prepared : (Future.mk seed (some result)).prepare s = some u := by
    rw [Future.prepare,spawned before.free]
    exact install
  have queue : u.jobs = [.reaction (.handlers (resolver k) good bad) arg,
      Inner.job n t.next seed] := by
    change t.jobs ++ _ = _
    rw [show t.jobs = s.jobs from seeded_jobs s seed,head]
    rfl
  have beforeChild : Open k tail u := Inner.attached_open ok _ _
  have fresh := ok.free.above
  have separate : promise t.next ≠ promise k := promise_ne (by omega)
  obtain ⟨unused,waiting⟩ := Inner.child_slot t n seed
  have first := returned_step beforeChild queue select separate (by rw [waiting]; rfl)
  let v := returned u k (promise t.next) fn arg [Inner.job n t.next seed]
  have frame : Frame k tail v := returned_frame beforeChild _ _ _ _
  have next : v.jobs = [Inner.job n t.next seed,.thenable (promise k) (promise t.next) 0] := rfl
  have unclaimed : v.cells t.next = some (promise t.next,false) := by
    simp [v,returned,PromiseChains.Finally.invoked,resolver,Promises.State.mark,
      Promises.State.record,show t.next ≠ k by omega,u,unused]
  have second := Inner.step next unclaimed waiting result
  have still := Inner.finished_frame frame fresh (show t.next < v.next from Nat.lt_succ_self _)
    n seed result
  obtain ⟨settled,follow⟩ := Inner.finished_status v k n t.next seed result
  obtain ⟨out,later,done⟩ := Follow.finish still follow settled
  have ran := dispatch_cons queue first (dispatch_cons next second later)
  refine ⟨⟨.reaction (.handlers (resolver k) good bad) arg ::
    Inner.job n t.next seed :: out.seen,out.last⟩,?_,done⟩
  rw [Future.run,prepared]
  exact ran

theorem Future.completed (before : Open k tail s)
    (head : s.jobs = [.reaction (.handlers (resolver k) good bad) arg])
    (select : chosen good bad arg = some fn) (future : Future) :
    ∃ report, future.run s = some report ∧ Ready k future.output tail report.last := by
  obtain ⟨seed,inner⟩ := future
  cases inner with
  | none => exact returned_promise before head select seed
  | some out => exact returned_chain before head select seed out

end
end ECMA.PromiseAdoption
