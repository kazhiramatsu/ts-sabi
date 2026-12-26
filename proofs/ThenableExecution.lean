import ThenableRuntime

namespace ECMA.Thenables.Model
open Objects
open Promises (Host Outcome Job Resolver PromiseEvent QueueTrace Status)

theorem drained {h : Host} {s t : Promises.State} {k : Nat} {seen : List Job}
    (ran : drain h k s = some (seen,t)) : QueueTrace h s seen t := by
  induction k generalizing s seen with
  | zero => cases ran; exact .stop _
  | succ k ih =>
    rw [drain] at ran
    cases head : s.jobs with
    | nil => simp [head] at ran
    | cons j tail =>
      cases turned : Promises.step h s with
      | none => simp [head,turned] at ran
      | some pair =>
        obtain ⟨u,result⟩ := pair
        cases result with
        | some => simp [head,turned] at ran
        | none =>
          cases rest : drain h k u with
          | none => simp [head,turned,rest] at ran
          | some done =>
            obtain ⟨later,v⟩ := done
            simp [head,turned,rest] at ran
            obtain ⟨rfl,rfl⟩ := ran
            exact .turn head turned (ih rest)

structure Snapshot where
  first : Option Status
  final : Option Status
  outer : Option (Ref × Bool)
  reaction : Option (Ref × Bool)
  fresh : Option (Ref × Bool)
  log : Option Int
  pending : List Job
  events : List PromiseEvent

def snapshot (s : Promises.State) : Snapshot :=
  ⟨s.promises 1,s.promises 2,s.cells 0,s.cells 1,s.cells 2,log s.heap,s.jobs,s.events⟩

def early (p : Program) (x : Int) : List PromiseEvent :=
  [.getThen (receiver p)] ++ (calls p x).map PromiseEvent.object ++
    (if p.exit.deferred then [] else [.settle 1 (p.outcome x)]) ++
    [.object (.define logCell logKey (.big (p.resume x)))]

def waiting (p : Program) (x : Int) : Snapshot :=
  let result := if p.exit.deferred then
    Status.pending [.handlers chainPair (some narrowId) none] else .settled (p.outcome x)
  let queue := if p.exit.deferred then [.thenable 1 (receiver p) callbackId] else [eventJob p x]
  ⟨some result,some (.pending []),some (1,true),some (2,false),none,
    some (p.resume x),queue,early p x⟩

def events (p : Program) (x : Int) : List PromiseEvent :=
  let callback := if p.exit.deferred then
    [.callThen (receiver p) callbackId callbackPair,
     .object (.call effectId (.ref (receiver p)) []),
     .object (.define logCell logKey (.big (p.finalLog x))),.settle 1 (p.outcome x)] else []
  let reaction := if p.exit.rejecting then [] else [.handler narrowId (p.outcome x)]
  early p x ++ callback ++ reaction ++ [.settle 2 (p.outcome x)]

def expected (p : Program) (x : Int) : Snapshot :=
  let status := Status.settled (p.outcome x)
  let fresh := if p.exit.deferred then some (1,true) else none
  ⟨some status,some status,some (1,true),some (2,true),fresh,some (p.finalLog x),[],events p x⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem before_jobs (p : Program) (x : Int) :
    (execute p x).map snapshot = some (waiting p x) := by
  obtain ⟨proxy,getter,after,exit⟩ := p
  cases proxy <;> cases exit <;> rfl'

theorem after_jobs (p : Program) (x : Int) :
    (run p x).map (fun (seen,t) => (seen,snapshot t)) = some (jobs p x,expected p x) := by
  obtain ⟨proxy,getter,after,exit⟩ := p
  cases exit with
  | thrown => cases proxy <;> rfl'
  | callback write fails value => cases fails <;> cases proxy <;> rfl'

theorem total (p : Program) (x : Int) :
    ∃ s t, execute p x = some s ∧ snapshot s = waiting p x ∧
      run p x = some (jobs p x,t) ∧ snapshot t = expected p x ∧
      QueueTrace (host p x) s (jobs p x) t := by
  obtain ⟨s,entered,ready⟩ := Option.map_eq_some_iff.mp (before_jobs p x)
  obtain ⟨⟨seen,t⟩,ran,done⟩ := Option.map_eq_some_iff.mp (after_jobs p x)
  change (seen,snapshot t) = _ at done
  obtain ⟨rfl,after⟩ := Prod.mk.inj done
  refine ⟨s,t,entered,ready,ran,after,?_⟩
  unfold run at ran
  rw [entered] at ran
  exact drained (k := (jobs p x).length) ran

theorem locked_pairs (p : Program) (x : Int) {t : Promises.State} {seen : List Job}
    (ran : run p x = some (seen,t)) :
    t.cells outer.cell = some (1,true) ∧ t.cells chainPair.cell = some (2,true) ∧
    (p.exit.deferred → t.cells callbackPair.cell = some (1,true)) := by
  obtain ⟨_,_,_,_,reported,after,_⟩ := total p x
  cases Option.some.inj (reported.symm.trans ran)
  refine ⟨congrArg Snapshot.outer after,congrArg Snapshot.reaction after,?_⟩
  intro deferred
  simpa [expected,deferred,snapshot,callbackPair] using congrArg Snapshot.fresh after

end ECMA.Thenables.Model
