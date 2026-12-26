import PromiseRaceQueue
import AsyncChain

namespace ECMA.PromiseRace
open Promises (Job QueueTrace)
open Promises.Combinators.Source (advance advance_trace)
open Promises.Deferred (Side Reply Signal History history reactionOrder)
open PromiseChains (World Link Stage Pending Space Ready promise front enqueued)

def chosen : History → Option Reply
  | .empty => none
  | .first _ x | .both _ x _ => some x

def target (stages : List Stage) := promise (base + stages.length)

theorem win_ready {s : World} {h : History} {links : List Link} (x : Reply)
    (armed : Armed h links s) : Ready base (result x) links (win s x links) := by
  have upper := armed.space.above
  refine ⟨?_,rfl,?_,?_⟩
  · simp [win,Promises.State.record,Promises.State.putStatus,result_outcome]
  · apply PromiseChains.pending_transfer armed.pending
    intro j high
    have idx : j ≠ 2 := by unfold base at high; omega
    simp [win,Promises.State.record,Promises.State.putStatus,Promises.State.mark,
      resultPair,idx,PromiseChains.promise_ne (Nat.ne_of_gt high)]
  · refine ⟨upper,?_,?_⟩
    · intro j bound
      change s.next ≤ j at bound
      have gt : base < j := by omega
      simp [win,Promises.State.record,Promises.State.putStatus,
        PromiseChains.promise_ne (Nat.ne_of_gt gt),Promises.State.mark,armed.space.promises j bound]
    · intro j bound
      change s.next ≤ j at bound
      have idx : j ≠ 2 := by unfold base at upper; omega
      simp [win,Promises.State.record,Promises.State.putStatus,Promises.State.mark,
        resultPair,idx,armed.space.cells j bound]

theorem drain {s : World} {h : History} {links : List Link} {x : Reply}
    (armed : Armed h links s) (pick : chosen h = some x) :
    advance h.count ⟨frame,s⟩ = some ⟨frame,win s x links⟩ := by
  cases h with
  | empty => cases pick
  | first side first =>
    have eq : first = x := Option.some.inj pick
    subst x
    have head : s.jobs = job side first :: [] := armed.queue
    rw [History.count,advance,first_turn armed head]
    rfl
  | both side first second =>
    have eq : first = x := Option.some.inj pick
    subst x
    have head : s.jobs = job side first :: [job side.other second] := armed.queue
    have locked : (win s first links).cells 2 = some (promise base,true) := rfl
    rw [History.count,advance,first_turn armed head]
    change advance 1 ⟨frame,{win s first links with
        jobs := job side.other second :: (win s first links).jobs}⟩ = _
    rw [advance,second_turn _ _ _ locked]
    rfl

theorem fifo {s : World} {h : History} {links : List Link} {x : Reply}
    (armed : Armed h links s) (pick : chosen h = some x) :
    QueueTrace {} s s.jobs (win s x links) := by
  obtain ⟨seen,size,trace⟩ := advance_trace (drain armed pick)
  have count : s.jobs.length = seen.length :=
    by rw [armed.queue,(Promises.Deferred.queued _).1,size]
  have order := trace.dispatched (Nat.le_of_eq count)
  change seen.take s.jobs.length = s.jobs at order
  rw [count,List.take_length] at order
  rw [← order]
  exact trace

theorem last_pending {i : Nat} {links : List Link} {s : World}
    (current : s.promises (promise i) = some (.pending (front i links)))
    (tail : Pending i links s) :
    s.promises (promise (i + links.length)) = some (.pending []) := by
  induction links generalizing i with
  | nil => exact current
  | cons l rest ih =>
    rw [List.length_cons,show i + (rest.length+1) = i+1+rest.length by omega]
    exact ih tail.2.1 tail.2.2

theorem stalled {s : World} {stages : List Stage}
    (armed : Armed .empty (stages.map Stage.link) s) :
    s.jobs = [] ∧ s.promises (target stages) = some (.pending []) ∧
    ∀ h : Promises.Host, Promises.step h s = none := by
  have idle : s.jobs = [] := armed.queue
  have waiting := last_pending armed.current armed.pending
  rw [List.length_map] at waiting
  exact ⟨idle,waiting,fun _ => by simp [Promises.step,idle]⟩

theorem aligned (stages : List Stage) (j : Nat) :
    (stages.map Stage.link)[j]? = (callbacks stages)[base+j]? := by
  simp [callbacks,List.getElem?_append_right]

theorem finish_links (env : Effect.Store) {links : List Link} {stages : List Stage}
    {i : Nat} {input : PromiseChains.Result} {s : World}
    (indexed : ∀ j, (stages.map Stage.link)[j]? = links[i+j]?)
    (ready : Ready i input (stages.map Stage.link) s) :
    ∃ t, AsyncChains.stages env links stages s = some t ∧
      t.depths.length = AsyncChains.cost env stages ∧
      t.world.promises (promise (i + stages.length)) =
        some (.settled (PromiseChains.Sequence.eval env input stages).outcome) ∧
      t.world.jobs = [] := by
  induction stages generalizing i input s with
  | nil => exact ⟨⟨[],s⟩,rfl,rfl,ready.current,ready.queue⟩
  | cons stage tail ih =>
    have next : ∀ j, (tail.map Stage.link)[j]? = links[i+1+j]? := by
      intro j
      rw [show i + 1 + j = i + (j + 1) by omega]
      simpa using indexed (j+1)
    rw [List.length_cons,show i + (tail.length+1) = i+1+tail.length by omega,PromiseChains.Sequence.eval]
    cases stage with
    | action l =>
      have hit : links[i]? = some l := by simpa [Stage.link] using (indexed 0).symm
      obtain ⟨u,step,rest⟩ := PromiseChains.step_ready env hit (tail := tail.map Stage.link) ready
      obtain ⟨t,ran,len,status,idle⟩ := ih next rest
      refine ⟨t.prepend [s.jobs.length],?_,?_,status,idle⟩
      · simp [AsyncChains.stages,PromiseChains.one,step,ran]
      · simp [AsyncChains.Segment.prepend,AsyncChains.cost,len,Nat.add_comm]
    | cleanup code =>
      obtain ⟨turns,done,extra,rest⟩ := PromiseChains.cleanup_progress (code := code)
        (tail := tail.map Stage.link) ready (code.eval env)
      obtain ⟨t,ran,len,status,idle⟩ := ih next rest
      refine ⟨t.prepend (s.jobs.length :: turns.previous.map (fun w => w.jobs.length)),?_,?_,status,idle⟩
      · simp [AsyncChains.stages,done,ran]
      · simp only [AsyncChains.Segment.prepend,List.length_append,List.length_cons,List.length_map,
          AsyncChains.cost,len,extra]
        cases code.eval env <;> simp <;> omega

end ECMA.PromiseRace
