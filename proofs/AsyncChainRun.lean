import AsyncChain

/- Every stage runs through the native queue. A direct return's extra
   thenable job may see a pending or an already settled terminal promise.
   The job descriptor is chosen by its actual place in the FIFO queue. -/
namespace ECMA.AsyncChains
open Objects Promises PromiseChains

section
variable {i : Nat} {input : PromiseChains.Result} {last : List Reaction} {o : Outer}
    {chain : List Stage} {links : List Link} {s : World} {c : Control}

theorem stages_finish (env : Effect.Store)
    (indexed : ∀ j, (chain.map Stage.link)[j]? = links[i+j]?)
    (ok : Frame i (chain.map Stage.link) last input o s)
    (queued : s.jobs = jobs i input last (chain.map Stage.link)) :
    ∃ t, stages env links chain s = some t ∧
      t.depths.length = cost env chain ∧
      Frame (i+chain.length) [] last (Sequence.eval env input chain) o t.world ∧
      t.world.jobs = jobs (i+chain.length) (Sequence.eval env input chain) last [] := by
  induction chain generalizing i input s with
  | nil => exact ⟨⟨[],s⟩,rfl,rfl,ok,queued⟩
  | cons stage tail ih =>
    have aligned : ∀ j, (tail.map Stage.link)[j]? = links[i+1+j]? := by
      intro j
      rw [show i + 1 + j = i + (j+1) by omega]
      simpa using indexed (j+1)
    rw [List.length_cons,show i + (tail.length+1) = i + 1 + tail.length by omega,Sequence.eval]
    cases stage with
    | action l =>
      have hit : links[i]? = some l := by simpa [Stage.link] using (indexed 0).symm
      obtain ⟨u,ran,next,order⟩ := Frame.action env [] hit
        (tail := tail.map Stage.link) ok queued
      obtain ⟨t,later,len,done,final⟩ := ih aligned next order
      refine ⟨t.prepend [s.jobs.length],by simp [stages,ran,later],?_,done,final⟩
      simp [Segment.prepend,cost,len,Nat.add_comm]
    | cleanup code =>
      obtain ⟨turns,ran,extra,next,order⟩ := Frame.cleanup (code := code)
        (tail := tail.map Stage.link) ok queued (code.eval env)
      obtain ⟨t,later,len,done,final⟩ := ih aligned next order
      refine ⟨t.prepend (s.jobs.length :: turns.previous.map (fun w => w.jobs.length)),
        by simp [stages,ran,later],?_,done,final⟩
      simp only [Segment.prepend,List.length_append,List.length_cons,List.length_map,cost,len,extra]
      cases code.eval env <;> simp <;> omega

theorem direct_finish (env : Effect.Store)
    (permitted : directHead chain = true)
    (ok : Frame 0 (chain.map Stage.link) [] input o s)
    (queued : s.jobs = jobs 0 input [] (chain.map Stage.link) ++
      [adoptJob (host env (chain.map Stage.link)) o chain.length]) :
    let out := Sequence.eval env input chain
    ∃ t cell, direct env (chain.map Stage.link) chain s = some t ∧
      t.depths.length = cost env chain + 1 ∧
      Frame chain.length [] [.adopt ⟨promise o.index,cell⟩] out ⟨o.index,cell,false⟩ t.world ∧
      t.world.jobs = [.reaction (.adopt ⟨promise o.index,cell⟩) out.outcome] := by
  cases chain with
  | nil =>
    obtain ⟨t,ran,next,order⟩ := ok.adopt (host env []) queued
    exact ⟨⟨[s.jobs.length],t⟩,s.next,by simp [direct,one,ran],rfl,next,order⟩
  | cons stage tail =>
    cases stage with
    | cleanup => contradiction
    | action link =>
      let all := link :: tail.map Stage.link
      let h := host env all
      have found : all[0]? = some link := rfl
      obtain ⟨u,ran,first,order⟩ := Frame.action env [adoptJob h o (tail.length+1)] found
        (tail := tail.map Stage.link) ok queued
      have after : u.jobs = adoptJob h o (1+(tail.map Stage.link).length) ::
          jobs 1 (link.eval env input) [] (tail.map Stage.link) := by
        simpa [List.length_map,Nat.add_comm 1] using order
      obtain ⟨v,adopted,ready,pending⟩ := first.adopt h after
      have aligned : ∀ j, (tail.map Stage.link)[j]? = all[1+j]? := by
        intro j
        simp [all,Nat.add_comm 1]
      obtain ⟨t,later,len,done,final⟩ := stages_finish env aligned ready pending
      rw [Nat.add_comm 1] at done
      refine ⟨t.prepend [s.jobs.length,u.jobs.length],u.next,?_,?_,done,final⟩
      · change direct env all (.action link :: tail) s = _
        have next : one (host env all) u = some v := by change one h u = _; simp [one,adopted]
        simp [direct,ran,next,later]
      · simp [Segment.prepend,cost,len]
        omega

theorem begin_wait (env : Effect.Store) (waited : c.waited = true)
    (ready : Ready 0 input (chain.map Stage.link) s) :
    ∃ entered, begin env chain c s = some (promise s.next,entered) ∧
      0 < entered.nextTag ∧
      entered.suspended 0 = some ⟨(outer s).pair,c.resume env⟩ ∧
      Frame 0 (chain.map Stage.link) [.resume 0] input (outer s) entered.world ∧
      entered.world.jobs = jobs 0 input [.resume 0] (chain.map Stage.link) := by
  obtain ⟨made,ok,queued⟩ := allocate ready
  obtain ⟨t,registered,next,order⟩ := ok.attach queued (.resume 0)
  let fresh : AsyncFunctions.State := {world := allocated s, fresh := promise s.next + 1}
  let frame : AsyncFunctions.Suspension := ⟨(outer s).pair,c.resume env⟩
  refine ⟨fresh.save frame t,?_,Nat.zero_lt_succ _,rfl,next,order⟩
  have native := ok.native
  rw [List.length_map,Nat.zero_add] at native registered
  let h := host env (chain.map Stage.link)
  have reuse := native_reuse h fresh.fresh (allocated s) (promise chain.length) native
  have paused : AsyncFunctions.suspend h frame (.ref (promise chain.length)) fresh =
      some (fresh.save frame t) := by
    simp only [AsyncFunctions.suspend,_root_.guard]
    change (do
      let (p,world) ← promiseResolve h fresh.fresh (.ref (promise chain.length)) (allocated s)
      let world ← subscribe p 0 world
      return fresh.save frame world) = _
    simp [reuse,subscribe,registered]
  simp only [begin,AsyncFunctions.start,AsyncFunctions.allocate,made,Control.waiting waited,
    AsyncFunctions.runSegment,Option.bind_eq_bind,Option.bind_some]
  change (do return (promise s.next,← AsyncFunctions.suspend h frame
    (.ref (promise chain.length)) fresh)) = _
  rw [paused]
  rfl

theorem begin_bare (env : Effect.Store) (bare : c.waited = false)
    (transparent : c.transparent = true) (ready : Ready 0 input (chain.map Stage.link) s) :
    ∃ entered, begin env chain c s = some (promise s.next,entered) ∧
      Frame 0 (chain.map Stage.link) [] input {outer s with locked := true} entered.world ∧
      entered.world.jobs = jobs 0 input [] (chain.map Stage.link) ++
        [adoptJob (host env (chain.map Stage.link)) (outer s) chain.length] := by
  obtain ⟨made,ok,queued⟩ := allocate ready
  let h := host env (chain.map Stage.link)
  obtain ⟨t,ran,next,order⟩ := ok.lock h rfl queued
  rw [List.length_map,Nat.zero_add] at ran order
  refine ⟨{world := t, fresh := promise s.next+1},?_,next,order⟩
  simp only [begin,AsyncFunctions.start,AsyncFunctions.allocate,made,
    Control.bare bare transparent,AsyncFunctions.Body.ret,AsyncFunctions.runSegment,
    AsyncFunctions.exitOutcome,forward,Option.bind_eq_bind,Option.bind_some]
  unfold h at ran
  simp [ran]
  rfl

end
end ECMA.AsyncChains
