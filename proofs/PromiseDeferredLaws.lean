import PromiseDeferredRun

namespace ECMA.Promises.Deferred
open Combinators (Session turn)
open Combinators.Source (advance advance_trace PendingForever)

theorem History.take_count (h : History) : h.take h.count = h := by
  cases h <;> rfl

theorem observation (m : Method) (cmds : List Signal) :
    let h := history cmds
    let answer := expected m h
    checkpoint m cmds h.count = some (answer,0,answer.length) := by
  intro h answer
  rw [checkpoints]
  change predicted m h h.count = _
  simp [predicted,History.take_count,answer]

theorem observation_pending {m : Method} {s : Promises.State}
    (observed : observe m s = some .pending) :
    s.promises arena.target = some (.pending []) := by
  obtain ⟨status,found,rest⟩ := Option.bind_eq_some_iff.mp observed
  split at rest
  · exact found
  all_goals simp [bind,Option.bind_eq_some_iff,pure] at rest

theorem forever {m : Method} {t : Session} (observed : observe m t.state = some .pending)
    (idle : t.state.jobs = []) : PendingForever arena t := by
  have stop : turn {} t = none := by simp [turn,Promises.step,idle]
  refine ⟨observation_pending observed,stop,?_⟩
  intro n
  rw [advance,stop]
  rfl

def Execution (m : Method) (cmds : List Signal) (answer : Answer) : Prop :=
  ∃ r t, registered m cmds = some r ∧
    execute m cmds r.state.jobs.length = some t ∧
    QueueTrace {} r.state r.state.jobs t.state ∧
    t.state.jobs = [] ∧ observe m t.state = some answer ∧
    lengthOf t.state = answer.length ∧ (answer = .pending → PendingForever arena t)

theorem total (m : Method) (cmds : List Signal) :
    Execution m cmds (expected m (history cmds)) := by
  let h := history cmds
  let r := h.session m
  have count : r.state.jobs.length = h.count := (queued h).1
  obtain ⟨t,ran,seen⟩ := Option.bind_eq_some_iff.mp (observation m cmds)
  have run : advance h.count r = some t := by
    rw [executes] at ran
    exact ran
  obtain ⟨events,len,trace⟩ := advance_trace run
  have size : r.state.jobs.length = events.length := count.trans len.symm
  have order := trace.dispatched (Nat.le_of_eq size)
  rw [size,List.take_length] at order
  obtain ⟨answer,observed,same⟩ := Option.bind_eq_some_iff.mp seen
  change some (answer,t.state.jobs.length,lengthOf t.state) = _ at same
  simp only [Option.some.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,sizeJobs,length⟩ := same
  have idle := List.eq_nil_of_length_eq_zero sizeJobs
  refine ⟨r,t,registration m cmds,?_,?_,idle,observed,length,?_⟩
  · rw [count]
    exact ran
  · rw [← order]
    exact trace
  · intro pending
    rw [pending] at observed
    exact forever observed idle

theorem execution_iff {m : Method} {cmds : List Signal} {answer : Answer} :
    Execution m cmds answer ↔ answer = expected m (history cmds) := by
  constructor
  · rintro ⟨r,t,reg,ran,_,_,seen,_⟩
    obtain ⟨u,v,other,done,_,_,actual,_⟩ := total m cmds
    rw [reg] at other
    cases other
    rw [ran] at done
    cases done
    exact Option.some.inj (seen.symm.trans actual)
  · rintro rfl
    exact total m cmds

theorem saturated (later : List Signal) (s : Side) (x y : Reply) :
    later.foldl History.add (.both s x y) = .both s x y := by
  induction later with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem full_history (side : Side) (x y : Reply) (later : List Signal) :
    history (⟨side,x⟩ :: ⟨side.other,y⟩ :: later) = .both side x y := by
  cases side <;> simp [history,History.add,Side.other,saturated]

theorem allSettled_order (side : Side) (x y : Reply) (later : List Signal) :
    Execution .allSettled (⟨side,x⟩ :: ⟨side.other,y⟩ :: later)
      (if side = .left then .snapshots x y else .snapshots y x) := by
  rw [execution_iff,full_history]
  cases side <;> rfl

theorem any_errors_order (side : Side) (x y : Int) (later : List Signal) :
    Execution .any (⟨side,.rejected x⟩ :: ⟨side.other,.rejected y⟩ :: later)
      (if side = .left then .aggregate x y else .aggregate y x) := by
  rw [execution_iff,full_history]
  cases side <;> rfl

theorem any_first (side : Side) (x : Int) (later : List Signal) :
    Execution .any (⟨side,.fulfilled x⟩ :: later) (.winner x) := by
  rw [execution_iff,history,List.foldl_cons]
  change _ = expected .any (later.foldl History.add (.first side (.fulfilled x)))
  induction later with
  | nil => rfl
  | cons cmd tail ih =>
    rw [List.foldl_cons,History.add]
    split
    · exact ih
    · rw [saturated]
      rfl

theorem allSettled_pending (cmds : List Signal) :
    Execution .allSettled cmds .pending ↔ (history cmds).count < 2 := by
  rw [execution_iff]
  cases history cmds with
  | empty => simp [expected,History.count]
  | first _ _ => simp [expected,History.count]
  | both side _ _ => cases side <;> simp [expected,History.count]

theorem any_pending (cmds : List Signal) :
    Execution .any cmds .pending ↔
      history cmds = .empty ∨ ∃ side e, history cmds = .first side (.rejected e) := by
  rw [execution_iff]
  cases history cmds with
  | empty => simp [expected]
  | first side x => cases x <;> simp [expected]
  | both side x y => cases side <;> cases x <;> cases y <;> simp [expected]

def Reply.raceAnswer : Reply → Answer
  | .fulfilled x => .winner x
  | .rejected e => .rejection e

theorem race_first (side : Side) (x : Reply) (later : List Signal) :
    Execution .race (⟨side,x⟩ :: later) x.raceAnswer := by
  rw [execution_iff,history,List.foldl_cons]
  change _ = expected .race (later.foldl History.add (.first side x))
  induction later with
  | nil => cases x <;> rfl
  | cons cmd tail ih =>
    rw [List.foldl_cons,History.add]
    split
    · exact ih
    · rw [saturated]
      cases x <;> rfl

theorem race_pending (cmds : List Signal) : Execution .race cmds .pending ↔ cmds = [] := by
  cases cmds with
  | nil => rw [execution_iff]; simp [history,expected]
  | cons cmd tail =>
    obtain ⟨side,x⟩ := cmd
    rw [execution_iff,← execution_iff.mp (race_first side x tail)]
    cases x <;> simp [Reply.raceAnswer]

theorem all_first_rejection (side : Side) (e : Int) (later : List Signal) :
    Execution .all (⟨side,.rejected e⟩ :: later) (.rejection e) := by
  rw [execution_iff,history,List.foldl_cons]
  change _ = expected .all (later.foldl History.add (.first side (.rejected e)))
  induction later with
  | nil => rfl
  | cons cmd tail ih =>
    rw [List.foldl_cons,History.add]
    split
    · exact ih
    · rw [saturated]
      rfl

theorem all_order (side : Side) (x y : Int) (later : List Signal) :
    Execution .all (⟨side,.fulfilled x⟩ :: ⟨side.other,.fulfilled y⟩ :: later)
      (if side = .left then .values x y else .values y x) := by
  rw [execution_iff,full_history]
  cases side <;> rfl

theorem all_pending (cmds : List Signal) :
    Execution .all cmds .pending ↔
      history cmds = .empty ∨ ∃ side x, history cmds = .first side (.fulfilled x) := by
  rw [execution_iff]
  cases history cmds with
  | empty => simp [expected]
  | first side x => cases x <;> simp [expected]
  | both side x y => cases side <;> cases x <;> cases y <;> simp [expected]

end ECMA.Promises.Deferred
