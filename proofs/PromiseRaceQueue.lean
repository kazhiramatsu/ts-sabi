import PromiseRaceChain

namespace ECMA.PromiseRace
open Promises (Job QueueTrace)
open Promises.Combinators (Session turn)
open Promises.Combinators.Source (advance advance_trace)
open Promises.Deferred (Side Reply Signal History history reactionOrder)
open PromiseChains (World Result Link Stage Pending Space Ready promise front enqueued)

private theorem fresh (h : History) (log : List Promises.PromiseEvent) :
    PromiseChains.Fresh base none (queued h log) := by
  constructor
  · cases h with
    | empty => rfl
    | first side _ | both side _ _ => cases side <;> rfl
  · rfl
  · intro j lt
    have diff : promise j ≠ promise base := PromiseChains.promise_ne (Nat.ne_of_gt lt)
    unfold base at lt
    have one (side : Side) : promise j ≠ side.index + 1 := by
      change 3*j+1 ≠ side.index + 1
      cases side <;> simp [Side.index] <;> omega
    cases h <;> simp [queued,chronological,waiting,initial,Promises.Deferred.commit,
      Promises.Deferred.insert,Promises.Deferred.unregistered,Promises.State.record,
      Promises.State.putStatus,Promises.State.mark,Side.resolver,diff,
      one,show promise j ≠ 1 by change 3*j+1 ≠ 1; omega,
      show promise j ≠ 2 by change 3*j+1 ≠ 2; omega]
  · intro j lt
    unfold base at lt
    have diff (side : Side) : j ≠ side.index := by cases side <;> simp [Side.index] <;> omega
    cases h <;> simp [queued,chronological,waiting,initial,Promises.Deferred.commit,
      Promises.Deferred.insert,Promises.Deferred.unregistered,Promises.State.record,
      Promises.State.putStatus,Promises.State.mark,Side.resolver,
      diff,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega]

structure Armed (h : History) (links : List Link) (s : World) : Prop where
  current : s.promises (promise base) = some (.pending (front base links))
  unlocked : s.cells 2 = some (promise base,false)
  queue : s.jobs = h.world.jobs
  pending : Pending base links s
  space : Space (base + links.length) s

theorem installed (env : Effect.Store) (early late : List Signal) (stages : List Stage) :
    ∃ s, start env early late stages = some ⟨frame,s⟩ ∧
      Armed (history (reactionOrder early late)) (stages.map Stage.link) s := by
  let h := history (reactionOrder early late)
  let log := (history (early ++ late)).world.events
  obtain ⟨s,attached,kept,status,jobs,pending,space⟩ :=
    PromiseChains.install_ready env (callbacks stages) (stages.map Stage.link) (fresh h log)
  refine ⟨s,?_,status,?_,?_,pending,space⟩
  · simp only [start,registration,bind,Option.bind]
    rw [attached]
    rfl
  · rw [kept.cells 2 (by decide)]
    cases h with
    | empty => rfl
    | first side _ | both side _ _ => cases side <;> rfl
  · rw [jobs,enqueued,List.append_nil]
    change (queued h log).jobs = h.world.jobs
    cases h <;> rfl

def result : Reply → PromiseChains.Result
  | .fulfilled x => .success x
  | .rejected e => .failure e

theorem result_outcome (x : Reply) : (result x).outcome = x.outcome := by cases x <;> rfl

def win (s : World) (x : Reply) (links : List Link) : World :=
  let closed := (s.mark resultPair true).putStatus (promise base) (.settled x.outcome)
  {closed.record (.settle (promise base) x.outcome) with
    jobs := enqueued base links (some (result x))}

def job (side : Side) (x : Reply) : Job :=
  .reaction (.resume side.index) x.outcome

theorem first_turn {s : World} {h : History} {links : List Link} {side : Side} {x : Reply}
    {rest : List Job} (armed : Armed h links s) (queue : s.jobs = job side x :: rest) :
    let done := win s x links
    turn {} ⟨frame,s⟩ = some (⟨frame,{done with jobs := rest ++ done.jobs}⟩,none) := by
  have first : Promises.forward {} resultPair x.outcome {s with jobs := rest} =
      Promises.settle (promise base) x.outcome ({s with jobs := rest}.mark resultPair true) := by
    cases x <;> exact Promises.claim_open _ (pair := resultPair) armed.unlocked
  have current : ({s with jobs := rest}.mark resultPair true).promises (promise base) =
      some (.pending (front base links)) := armed.current
  rw [Promises.settle_fifo _ current] at first
  rw [turn,Promises.step,queue]
  intro done
  have publish : Promises.Combinators.publish {} frame {s with jobs := rest}
      (some (.single x.outcome)) = some {done with jobs := rest ++ done.jobs} := by
    have openPair : (({s with jobs := rest}).cells frame.pair.cell ==
        some (frame.pair.promise,true)) = false := by
      change (s.cells 2 == some (promise base,true)) = false
      rw [armed.unlocked]
      rfl
    simp only [Promises.Combinators.publish,openPair,Bool.false_eq_true,↓reduceIte,
      Promises.Combinators.render,bind,Option.bind]
    change Promises.forward {} resultPair x.outcome {s with jobs := rest} = _
    rw [first]
    simp only [done,win,enqueued,result_outcome]
    rfl
  cases side <;> simp [job,Side.index,Promises.dispatch,Promises.Combinators.route,
    Promises.Combinators.notify,show frame.arena.firstTag = 0 by rfl,
    show frame.slots = [none,none] by rfl,show ∀ i, frame.react i x.outcome =
      (frame,some (.single x.outcome)) by intro i; rfl,publish,_root_.guard]

theorem second_turn (s : World) (side : Side) (y : Reply)
    (locked : s.cells 2 = some (promise base,true)) :
    turn {} ⟨frame,{s with jobs := job side y :: s.jobs}⟩ = some (⟨frame,s⟩,none) := by
  cases side <;> simp [turn,Promises.step,job,Side.index,Promises.dispatch,
    Promises.Combinators.route,Promises.Combinators.notify,frame,arena,
    Promises.Combinators.Frame.react,Promises.Combinators.immediate,
    Promises.Combinators.publish,resultPair,locked,_root_.guard]

end ECMA.PromiseRace
