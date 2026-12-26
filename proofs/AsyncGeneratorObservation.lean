import AsyncGeneratorSchedule

/- Reconstruct responses from the request promises and their heap,
   without consulting the generator's history. A pending request is
   distinct from a rejected one. None means no valid observation. -/
namespace ECMA.AsyncGenerators
open Objects
open Generators (IteratorResult Reply)

inductive Observation where
  | pending
  | settled (reply : Reply)

def readIterator (hooks : Hooks) (p : Ref) (h : Heap) : Option IteratorResult := do
  let done ← ordinaryGet hooks 1 p doneKey (.ref p) h
  let .ok (.prim (.bool flag)) := done.result | none
  let value ← ordinaryGet hooks 1 p valueKey (.ref p) done.heap
  let .ok v := value.result | none
  return ⟨v,flag⟩

def observe (hooks : Hooks) (w : Promises.State) (p : Ref) : Option Observation := do
  match ← w.promises p with
  | .pending _ => return .pending
  | .rejected reason => return .settled (.error reason)
  | .fulfilled (.ref obj) => return .settled (.ok (← readIterator hooks obj w.heap))
  | .fulfilled _ => none

theorem inspect_iterator {h : Heap} {p : Ref} {it : IteratorResult} (hooks : Hooks)
    (shape : h p = iteratorObject it) :
    (h p).ownKeys = [valueKey,doneKey] ∧
    (h p).own valueKey = some {kind := .data it.value true} ∧
    (h p).own doneKey = some {kind := .data (.bool it.done) true} ∧
    ordinaryGet hooks 1 p doneKey (.ref p) h = some ⟨h,.ok (.bool it.done),[]⟩ ∧
    ordinaryGet hooks 1 p valueKey (.ref p) h = some ⟨h,.ok it.value,[]⟩ := by
  rw [shape]
  refine ⟨by rfl',rfl,rfl,?_,?_⟩ <;>
    simp only [ordinaryGet,Bind.bind,bindAction,current,Option.bind_some,shape] <;> rfl

theorem readIterator_exact {h : Heap} {p : Ref} {it : IteratorResult} (hooks : Hooks)
    (shape : h p = iteratorObject it) : readIterator hooks p h = some it := by
  obtain ⟨_,_,_,done,value⟩ := inspect_iterator hooks shape
  simp only [readIterator,done,Option.bind_eq_bind,Option.bind_some,value]
  rfl

namespace Projection

section
variable {s t : AsyncGenerators.State} {cmds : List Command} {root : Generators.State}
    {host : Promises.Host} {r : Response} {p : Ref} {w : Promises.State}

theorem observed_delivery (hooks : Hooks) (done : r.Delivered w) (seen : Visible w r) :
    observe hooks w r.entry.pair.promise = some (.settled r.reply) := by
  cases eq : r.reply with
  | ok it =>
    obtain ⟨ok,shape⟩ := delivered_result done seen eq
    simp [observe,ok,readIterator_exact hooks shape]
  | error => simp [observe,delivered_rejection done eq]

theorem Prefix.observable (checked : Prefix root cmds t) (hooks : Hooks) :
    t.refs.map (observe hooks t.world) =
      t.history.map (fun r => some (.settled r.reply)) ++
        List.replicate t.phase.queue.length (some .pending) := by
  simp only [AsyncGenerators.State.refs,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro r mem
    obtain ⟨ok,shape⟩ := checked.delivered r mem
    exact observed_delivery hooks ok shape
  · apply List.map_eq_replicate_iff.mpr
    intro e mem
    simp [observe,(checked.pending e mem).1]

theorem Prefix.settled_iff (checked : Prefix root cmds t) (hooks : Hooks) (reply : Reply) :
    (∃ p ∈ t.refs, observe hooks t.world p = some (.settled reply)) ↔
      reply ∈ t.history.map Response.reply := by
  rw [← List.mem_map,checked.observable]
  simp [List.mem_replicate]

-- Each request reserves an adjacent result reference. This is true
-- even if its promise is rejected and no wrapper ever becomes visible.
def Layout (s : AsyncGenerators.State) : Prop :=
  ∀ e ∈ s.history.map Response.entry ++ s.phase.queue, e.resultRef = e.pair.promise + 1

theorem Layout.transfer {more : List Entry} (before : Layout s)
    (new : ∀ e ∈ more, e.resultRef = e.pair.promise + 1)
    (fifo : FIFO s.history (s.phase.queue ++ more) t) : Layout t := by
  intro e mem
  obtain ⟨replies,history,order⟩ := fifo
  rw [history,List.map_append,List.append_assoc,order,← List.append_assoc] at mem
  exact (List.mem_append.mp mem).elim (before e) (new e)

theorem Layout.send {req : Generators.Request} (before : Layout s)
    (ran : AsyncGenerators.send host req s = some (p,t)) : Layout t := by
  obtain ⟨⟨pair,world⟩,created,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,queued,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have fifo := enqueue_fifo (r := {s.toRuntime with world, nextRef := s.nextRef + 2}) queued
  refine before.transfer ?_ fifo
  intro e mem
  cases List.mem_singleton.mp mem
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp created
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  rfl

theorem Layout.run (before : Layout s) (ran : AsyncGenerators.run host cmds s = some t) :
    Layout t := by
  induction cmds generalizing s with
  | nil => cases ran; exact before
  | cons c cmds ih =>
    cases c with
    | request =>
      rw [AsyncGenerators.run] at ran
      obtain ⟨⟨_,_⟩,sent,later⟩ := Option.bind_eq_some_iff.mp ran
      exact ih (before.send sent) later
    | job =>
      rw [AsyncGenerators.run] at ran
      obtain ⟨_,job,later⟩ := Option.bind_eq_some_iff.mp ran
      exact ih (before.transfer (more := []) (by nofun) (by simpa using step_fifo job)) later

theorem run_distinct_results {body : Body} {first : Ref} {world : Promises.State}
    (ran : run host cmds (start body first world) = some t) :
    ((t.history.map Response.entry ++ t.phase.queue).map Entry.resultRef).Nodup := by
  have layout := Layout.run (s := start body first world) (by nofun) ran
  have refs := run_distinct ran
  have eq : (t.history.map Response.entry ++ t.phase.queue).map Entry.resultRef =
      t.refs.map Nat.succ := by
    rw [AsyncGenerators.State.refs,List.map_map]
    exact List.map_congr_left layout
  rw [eq,List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun diff same => diff (Nat.succ.inj same)) refs

end
end Projection
end ECMA.AsyncGenerators
