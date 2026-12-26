import AsyncGeneratorQueueRun

namespace ECMA.AsyncGenerators.Queued
open Objects
open Projection (Prefix)

variable {f : File} {x : Int} {n m : Nat} {s t : AsyncGenerators.State} {answers : List Answer}

theorem exact_replies (ran : f.run x n = some t) (done : Closed.Completed (f.commands x) t) :
    f.output x = some answers ↔ t.history.map Response.reply = answers.map Answer.reply := by
  obtain ⟨sync,path,_⟩ := (File.checked ran).projection.path
  have hist : Generators.History Projection.baseHeap (f.producer.start x)
      (t.history.map (fun r => r.entry.request)) (t.history.map Response.reply) sync :=
    path.history
  rw [done.ordered,f.requests_eq] at hist
  simp only [File.output,hist.drive,bind,Option.bind]
  exact decoded_iff

theorem answer_count (ran : f.run x n = some t) (done : Closed.Completed (f.commands x) t)
    (out : f.output x = some answers) : answers.length = f.calls.length := by
  have size := congrArg List.length ((exact_replies ran done).mp out)
  simpa [done.count,f.requests_eq,File.inputs] using size.symm

theorem checkpoint_exists (ran : f.run x n = some t) (le : m ≤ n) :
    ∃ s, f.run x m = some s := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,f.later] at ran
  obtain ⟨s,shown,_⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨s,shown⟩

theorem prior_answers (ran : f.run x n = some t) (done : Closed.Completed (f.commands x) t)
    (out : f.output x = some answers) (prior : f.run x m = some s) :
    s.history.map Response.reply = (answers.take s.history.length).map Answer.reply := by
  obtain ⟨more,order⟩ := history_prefix ran done.quiet prior
  have final := (exact_replies ran done).mp out
  rw [List.map_take,← final,order,List.map_append]
  rw [List.take_append_of_le_length (by simp : s.history.length ≤
    (s.history.map Response.reply).length)]
  exact (List.take_of_length_le (by simp)).symm

def observations (hooks : Hooks) (refs : List Ref) (t : AsyncGenerators.State) :=
  refs.map (observe hooks t.world)

def atCheckpoint (answers : List Answer) (completed : Nat) :=
  (answers.take completed).map (fun a => some (Observation.settled a.reply)) ++
    List.replicate (answers.length - completed) (some Observation.pending)

-- Even when an injected return or throw has reached a finally block,
-- the visible response for each issued promise belongs to its exact
-- index. The unsettled suffix consists only of pending promises.
theorem checkpoint (ran : f.run x n = some t) (done : Closed.Completed (f.commands x) t)
    (out : f.output x = some answers) (prior : f.run x m = some s) (hooks : Hooks) :
    observations hooks s.refs s = atCheckpoint answers s.history.length := by
  let checked := File.checked prior
  have count := congrArg List.length checked.order
  rw [Closed.requests_append_jobs,f.requests_eq] at count
  simp only [List.length_append,List.length_map,File.inputs] at count
  have size : answers.length - s.history.length = s.phase.queue.length := by
    rw [answer_count ran done out]
    omega
  have replies := prior_answers ran done out prior
  have visible := congrArg (List.map (fun r => some (Observation.settled r))) replies
  rw [observations,checked.observable,atCheckpoint,size]
  simp only [List.map_map] at visible
  rw [show s.history.map (fun r => some (Observation.settled r.reply)) =
      (answers.take s.history.length).map (fun a => some (Observation.settled a.reply)) from visible]

theorem final_observations (ran : f.run x n = some t) (done : Closed.Completed (f.commands x) t)
    (out : f.output x = some answers) (hooks : Hooks) :
    observations hooks t.refs t = answers.map (fun a => some (Observation.settled a.reply)) := by
  have size : t.history.length = answers.length := by
    rw [answer_count ran done out,done.count,f.requests_eq,File.inputs,List.length_map]
  rw [checkpoint ran done out ran hooks,size]
  simp [atCheckpoint]

structure Inspection (f : File) (x : Int) (refs : List Ref) (answers : List Answer)
    (jobs : Nat) (s : AsyncGenerators.State) : Prop where
  actual : f.run x jobs = some s
  ordered : Prefix (f.producer.start x) (f.commands x ++ List.replicate jobs .job) s
  kept : s.refs = refs
  observed : ∀ hooks, observations hooks refs s = atCheckpoint answers s.history.length

def Delivers (f : File) (x : Int) (answers : List Answer) : Prop :=
  ∃ refs initial jobs t,
    f.apply x = some (refs,initial) ∧ initial.refs = refs ∧ refs.Nodup ∧
    refs.length = f.calls.length ∧ f.run x jobs = some t ∧
    Closed.Completed (f.commands x) t ∧ t.history.map Response.reply = answers.map Answer.reply ∧
    (∀ hooks, observations hooks refs t = answers.map (fun a => some (Observation.settled a.reply))) ∧
    (∀ m, m ≤ jobs ↔ ∃ s, Inspection f x refs answers m s)

theorem delivers_iff : Delivers f x answers ↔ f.output x = some answers := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,ran,done,order,_⟩
    exact (exact_replies ran done).mpr order
  · intro out
    obtain ⟨jobs,t,ran,done⟩ := f.total x
    obtain ⟨refs,initial,issued,same,kept,fresh,size⟩ := File.submitted ran
    refine ⟨refs,initial,jobs,t,issued,same,fresh,size,ran,done,(exact_replies ran done).mp out,?_,?_⟩
    · intro hooks
      rw [← kept]
      exact final_observations ran done out hooks
    intro m
    constructor
    · intro le
      obtain ⟨s,prior⟩ := checkpoint_exists ran le
      obtain ⟨ps,u,again,_,stable,_⟩ := File.submitted prior
      rw [issued] at again
      cases again
      refine ⟨s,prior,File.checked prior,stable,?_⟩
      intro hooks
      rw [← stable]
      exact checkpoint ran done out prior hooks
    · rintro ⟨_,inspected⟩
      exact bound ran done.quiet inspected.actual

end ECMA.AsyncGenerators.Queued
