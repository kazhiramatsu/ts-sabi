import PromiseDeferredContract
import PromiseRead

/- The chain is installed on the pending result of Promise.race before
   the host dispatches any input reactions. Both withResolvers holders
   are local, and all calls are synchronous with bigint arguments.
   Promise.resolve reuses the two native promises, so race allocates no
   wrapper, aggregate or array. Keep refs 1–15 for the inputs, holders
   and resolving functions. The result and all links use refs ≥ 19.
   Cells 3–6 are unused to align the private allocator with chain slots. -/
namespace ECMA.PromiseRace
open Promises (Job PromiseEvent)
open Promises.Combinators (Session)
open Promises.Deferred (Side Reply Signal History history commit submit signal prepare
  holderField promiseKey reactionOrder)
open PromiseChains (Result World Link Stage promise)

def base : Nat := 6

def resultPair : Promises.Resolver := ⟨promise base,2⟩

def arena : Promises.Combinators.Arena := {target := promise base,firstTag := 0}

def frame : Promises.Combinators.Frame := ⟨.race,arena,resultPair,[none,none]⟩

def enroll (s : World) : Option Session := do
  let a ← holderField s .left promiseKey
  let b ← holderField s .right promiseKey
  Promises.Combinators.start {} .race arena [.ref a,.ref b] s

def registered (early late : List Signal) : Option Session := do
  let t ← submit early (← prepare)
  let r ← enroll t
  let s ← submit late r.state
  _root_.guard (s.next == 3)
  return {r with state := {s with next := base + 1}}

-- The ordinary source links are indexed above all live input objects.
-- Entries below base only pad the callback lookup table.
def callbacks (stages : List Stage) : List Link :=
  List.replicate base (.thenCall none none) ++ stages.map Stage.link

def start (env : Effect.Store) (early late : List Signal) (stages : List Stage) :
    Option Session := do
  let r ← registered early late
  let t ← PromiseChains.install (PromiseChains.host env (callbacks stages)) base
    (stages.map Stage.link) r.state
  return {r with state := t}

def initial : World :=
  let created := Promises.Deferred.insert (promise base) 2 Promises.Deferred.unregistered
  let left := created.putStatus 1 (.pending [.resume 0])
  {left.putStatus 2 (.pending [.resume 1]) with next := 3}

def waiting : History → World
  | .empty => initial
  | .first side x => commit initial side x
  | .both side x y => commit (commit initial side x) side.other y

def chronological (h : History) (log : List PromiseEvent) : World :=
  {waiting h with events := log}

theorem enrolled_ok (h : History) : (enroll h.early).isSome = true := by
  cases h with
  | empty => rfl'
  | first side x => cases side <;> cases x <;> rfl'
  | both side x y => cases side <;> cases x <;> cases y <;> rfl'

def enrolled (h : History) := (enroll h.early).get (enrolled_ok h)

private theorem enrollment_tables (h : History) (p : Nat) :
    let a := (enrolled h).state
    let b := waiting h.arrayOrder
    a.promises p = b.promises p ∧ a.cells p = b.cells p := by
  intro a b
  cases h with
  | empty => exact ⟨rfl,rfl⟩
  | first side x =>
    match p with
    | 0 | 1 | 2 | _+3 => cases side <;> cases x <;> exact ⟨rfl,rfl⟩
  | both side x y =>
    match p with
    | 0 | 1 | 2 | _+3 => cases side <;> cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem enroll_eq (h : History) :
    enroll h.early = some ⟨frame,chronological h.arrayOrder h.world.events⟩ := by
  have refs := funext fun i => (enrollment_tables h i).1
  have cells := funext fun i => (enrollment_tables h i).2
  have layout :
      let a := enrolled h
      let b := chronological h.arrayOrder h.world.events
      a.frame = frame ∧ a.state.heap = b.heap ∧ a.state.next = b.next ∧
        a.state.jobs = b.jobs ∧ a.state.events = b.events := by
    cases h with
    | empty => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | first side x => cases side <;> cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | both side x y => cases side <;> cases x <;> cases y <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have same : enrolled h = ⟨frame,chronological h.arrayOrder h.world.events⟩ := by
    obtain ⟨f,heap,time,queue,events⟩ := layout
    rw [← f]
    conv => lhs; change Session.mk (enrolled h).frame (enrolled h).state
    congr 1
    change Promises.State.mk _ _ _ _ _ _ = _
    rw [refs,cells,heap,time,queue,events]
    rfl
  rw [← same,enrolled,Option.some_get]

theorem normal (cmds : List Signal) (h : History) :
    submit cmds (waiting h) = some (waiting (cmds.foldl History.add h)) := by
  induction cmds generalizing h with
  | nil => rfl
  | cons cmd tail ih =>
    have one : signal cmd (waiting h) = some (waiting (h.add cmd)) := by
      obtain ⟨side,reply⟩ := cmd
      cases h with
      | empty => cases side <;> cases reply <;> rfl'
      | first prior _ | both prior _ _ =>
        cases side <;> cases prior <;> cases reply <;> rfl'
    rw [submit,one,List.foldl_cons]
    exact ih _

theorem submitted (h : History) (late : List Signal) :
    submit late (chronological h.arrayOrder h.world.events) =
      some (chronological (late.foldl History.add h.arrayOrder)
        (late.foldl History.add h).world.events) := by
  cases h with
  | empty | first _ _ =>
    have events (v : History) : chronological v v.world.events = waiting v := by
      cases v <;> rfl
    simp only [events,History.arrayOrder,normal]
  | both side x y =>
    let s := chronological (History.both side x y).arrayOrder (History.both side x y).world.events
    have locked : submit late s = some s := by
      induction late with
      | nil => rfl
      | cons cmd tail ih =>
        have ignored : signal cmd s = some s := by
          obtain ⟨which,reply⟩ := cmd
          cases side <;> cases which <;> cases reply <;> rfl'
        rw [submit,ignored]
        exact ih
    rw [locked,Promises.Deferred.saturated]
    cases side <;> simp [History.arrayOrder,Promises.Deferred.saturated] <;> rfl

def queued (h : History) (log : List PromiseEvent) : World :=
  {chronological h log with next := base + 1}

theorem registration (early late : List Signal) :
    registered early late = some ⟨frame,
      queued (history (reactionOrder early late)) (history (early ++ late)).world.events⟩ := by
  have prior : submit early Promises.Deferred.unregistered = some (history early).early :=
    Promises.Deferred.early_submit early .empty
  have past : history (early ++ late) = late.foldl History.add (history early) :=
    List.foldl_append
  have time (h : History) (log : List PromiseEvent) : (chronological h log).next = 3 := by
    cases h <;> rfl
  simp only [registered,Promises.Deferred.prepared,bind,Option.bind,prior,enroll_eq,
    submitted,time,Promises.Deferred.history_order,past]
  rfl

end ECMA.PromiseRace
