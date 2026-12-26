import PromiseDeferredEarly

/- Replay in reaction order predicts every observed result, including
   the two distinct orders when both settlements precede enrollment.
   The execution witness retains the original, unreordered event log. -/
namespace ECMA.Promises.Deferred
open Combinators (Session)
open Combinators.Source (advance advance_trace PendingForever)

def mixedCheckpoint (m : Method) (early late : List Signal) (jobs : Nat) :=
  mixedExecute m early late jobs >>= report m

theorem replay_checkpoints (m : Method) (h : History) (jobs : Nat) :
    (advance jobs (h.session m) >>= report m) = predicted m h jobs := by
  have result := checkpoints m h.replay jobs
  rw [checkpoint,executes,replay_history] at result
  exact result

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1800000 in
theorem reversed_checkpoints (m : Method) (x y : Reply) (jobs : Nat) :
    let reversed := (History.both .right x y).enrolled m
    (advance jobs reversed >>= report m) = predicted m (.both .left y x) jobs := by
  intro reversed
  match jobs with
  | 0 | 1 | 2 | _+3 => cases m <;> cases x <;> cases y <;> rfl'

theorem mixed_checkpoints (m : Method) (early late : List Signal) (jobs : Nat) :
    mixedCheckpoint m early late jobs = predicted m (history (reactionOrder early late)) jobs := by
  rw [mixedCheckpoint,mixedExecute,mixed_registration]
  change (advance jobs (registeredState m early late) >>= report m) = _
  have chronology : history (early ++ late) = late.foldl History.add (history early) :=
    List.foldl_append
  rw [registeredState,history_order,chronology]
  cases history early with
  | empty => exact replay_checkpoints m (late.foldl History.add .empty) jobs
  | first side x => exact replay_checkpoints m (late.foldl History.add (.first side x)) jobs
  | both side x y =>
    cases side <;> simp only [History.arrayOrder,saturated]
    · exact replay_checkpoints m (.both .left x y) jobs
    · exact reversed_checkpoints m x y jobs

theorem mixed_observation (m : Method) (early late : List Signal) :
    let h := history (reactionOrder early late)
    let answer := expected m h
    mixedCheckpoint m early late h.count = some (answer,0,answer.length) := by
  simp [mixed_checkpoints,predicted,History.take_count]

structure MixedExecution (m : Method) (early late : List Signal) (answer : Answer) : Prop where
  chronology : ∀ r, mixedRegistration m early late = some r →
    r.state.events = (history (early ++ late)).world.events ∧
    r.state.jobs = (history (reactionOrder early late)).world.jobs
  run : ∃ r t, mixedRegistration m early late = some r ∧
    mixedExecute m early late r.state.jobs.length = some t ∧
    QueueTrace {} r.state r.state.jobs t.state ∧
    t.state.jobs = [] ∧ observe m t.state = some answer ∧
    lengthOf t.state = answer.length ∧ (answer = .pending → PendingForever arena t)

theorem mixed_total (m : Method) (early late : List Signal) :
    MixedExecution m early late (expected m (history (reactionOrder early late))) := by
  constructor
  · intro r registration
    rw [mixed_registration] at registration
    cases registration
    exact ⟨rfl,rfl⟩
  let h := history (reactionOrder early late)
  let r := registeredState m early late
  have count : r.state.jobs.length = h.count := (queued h).1
  obtain ⟨t,ran,seen⟩ := Option.bind_eq_some_iff.mp (mixed_observation m early late)
  have run : advance h.count r = some t := by
    rw [mixedExecute,mixed_registration] at ran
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
  refine ⟨r,t,mixed_registration m early late,?_,?_,idle,observed,length,?_⟩
  · rw [count]
    exact ran
  · rw [← order]
    exact trace
  · intro pending
    rw [pending] at observed
    exact forever observed idle

theorem mixed_execution_iff {m : Method} {early late : List Signal} {answer : Answer} :
    MixedExecution m early late answer ↔ answer = expected m (history (reactionOrder early late)) := by
  constructor
  · intro witness
    obtain ⟨r,t,reg,ran,_,_,seen,_⟩ := witness.run
    obtain ⟨u,v,other,done,_,_,actual,_⟩ := (mixed_total m early late).run
    rw [reg] at other
    cases other
    rw [ran] at done
    cases done
    exact Option.some.inj (seen.symm.trans actual)
  · rintro rfl
    exact mixed_total m early late

theorem any_registration_order (x y : Int) (later : List Signal) :
    let right : Signal := ⟨.right,.fulfilled y⟩
    let left : Signal := ⟨.left,.fulfilled x⟩
    MixedExecution .any [right,left] later (.winner x) ∧
    MixedExecution .any [right] (left :: later) (.winner y) ∧
    MixedExecution .any [] (right :: left :: later) (.winner y) := by
  simp only [mixed_execution_iff]
  exact ⟨execution_iff.mp (any_first .left x (⟨.right,.fulfilled y⟩ :: later)),
    execution_iff.mp (any_first .right y (⟨.left,.fulfilled x⟩ :: later)),
    execution_iff.mp (any_first .right y (⟨.left,.fulfilled x⟩ :: later))⟩

theorem race_registration_order (x y : Reply) (later : List Signal) :
    let right : Signal := ⟨.right,y⟩
    let left : Signal := ⟨.left,x⟩
    MixedExecution .race [right,left] later x.raceAnswer ∧
    MixedExecution .race [right] (left :: later) y.raceAnswer ∧
    MixedExecution .race [] (right :: left :: later) y.raceAnswer := by
  simp only [mixed_execution_iff]
  exact ⟨execution_iff.mp (race_first .left x (⟨.right,y⟩ :: later)),
    execution_iff.mp (race_first .right y (⟨.left,x⟩ :: later)),
    execution_iff.mp (race_first .right y (⟨.left,x⟩ :: later))⟩

theorem race_mixed_pending (early late : List Signal) :
    MixedExecution .race early late .pending ↔ early = [] ∧ late = [] := by
  rw [mixed_execution_iff,← execution_iff,race_pending,reactionOrder,List.append_eq_nil_iff]
  have empty : (history early).arrayOrder.replay = [] ↔ history early = .empty := by
    cases history early with
    | empty => simp [History.arrayOrder,History.replay]
    | first _ _ => simp [History.arrayOrder,History.replay]
    | both side x y => cases side <;> simp [History.arrayOrder,History.replay]
  rw [empty]
  cases early with
  | nil => simp [history]
  | cons cmd tail =>
    obtain ⟨side,x⟩ := cmd
    have nonempty : history (⟨side,x⟩ :: tail) ≠ .empty := by
      intro eq
      have first := execution_iff.mp (race_first side x tail)
      rw [eq] at first
      cases x <;> contradiction
    simp [nonempty]

theorem all_registration_order (x y : Int) (later : List Signal) :
    let right : Signal := ⟨.right,.rejected y⟩
    let left : Signal := ⟨.left,.rejected x⟩
    MixedExecution .all [right,left] later (.rejection x) ∧
    MixedExecution .all [right] (left :: later) (.rejection y) ∧
    MixedExecution .all [] (right :: left :: later) (.rejection y) := by
  simp only [mixed_execution_iff]
  exact ⟨execution_iff.mp (all_first_rejection .left x (⟨.right,.rejected y⟩ :: later)),
    execution_iff.mp (all_first_rejection .right y (⟨.left,.rejected x⟩ :: later)),
    execution_iff.mp (all_first_rejection .right y (⟨.left,.rejected x⟩ :: later))⟩

end ECMA.Promises.Deferred
