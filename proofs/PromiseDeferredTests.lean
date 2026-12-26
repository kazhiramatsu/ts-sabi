import PromiseDeferredContract

namespace ECMA.Promises.Deferred.Tests
set_option maxRecDepth 16000

-- Distinct capabilities and actual pending subscriptions before any
-- resolving function has been called.
example : Side.left.resolver ≠ Side.right.resolver := by decide
example : Side.left.resolveFn ≠ Side.left.rejectFn := by decide
example : Side.right.resolveFn ≠ Side.left.resolveFn := by decide
example (method : Method) :
    (start method).bind (fun t => t.state.promises 1) = some (.pending [.resume 0]) := by
  rw [registered_pending]; rfl
example (method : Method) :
    (start method).bind (fun t => t.state.promises 2) = some (.pending [.resume 1]) := by
  rw [registered_pending]; rfl

private def reversed (x y : Int) : List Signal :=
  [⟨.right,.rejected y⟩,⟨.right,.fulfilled x⟩,⟨.left,.fulfilled x⟩,⟨.left,.rejected y⟩]

example (x y : Int) : history (reversed x y) = .both .right (.rejected y) (.fulfilled x) := rfl
example (x y : Int) : checkpoint .allSettled (reversed x y) 0 = some (.pending,2,none) := by rfl'
example (x y : Int) : checkpoint .allSettled (reversed x y) 1 = some (.pending,1,none) := by rfl'
example (x y : Int) : checkpoint .allSettled (reversed x y) 2 =
    some (.snapshots (.fulfilled x) (.rejected y),0,some (.fromBig 2)) := by rfl'
example (x y n) : checkpoint .allSettled (reversed x y) (n+3) = none := by rfl'
example (x y : Int) : checkpoint .any (reversed x y) 1 = some (.pending,1,none) := by rfl'
example (x y : Int) : checkpoint .any (reversed x y) 2 = some (.winner x,0,none) := by rfl'

example (x y : Int) :
    checkpoint .any [⟨.right,.fulfilled x⟩,⟨.left,.fulfilled y⟩] 1 = some (.winner x,1,none) :=
  by rfl'
example (x y : Int) :
    checkpoint .any [⟨.right,.fulfilled x⟩,⟨.left,.fulfilled y⟩] 2 = some (.winner x,0,none) :=
  by rfl'
example (x y : Int) :
    checkpoint .any [⟨.right,.rejected y⟩,⟨.left,.rejected x⟩] 2 =
      some (.aggregate x y,0,some (.fromBig 2)) := by rfl'
example (x y : Int) (later : List Signal) :
    Execution .any (⟨.right,.rejected y⟩ :: ⟨.left,.rejected x⟩ :: later) (.aggregate x y) :=
  any_errors_order .right y x later
example (x y : Reply) (later : List Signal) :
    Execution .allSettled (⟨.right,y⟩ :: ⟨.left,x⟩ :: later) (.snapshots x y) :=
  allSettled_order .right y x later
example (x : Int) (later : List Signal) :
    Execution .any (⟨.right,.fulfilled x⟩ :: later) (.winner x) := any_first ..

example (x : Int) : Execution .any [⟨.left,.rejected x⟩,⟨.left,.fulfilled 2⟩] .pending :=
  execution_iff.mpr rfl
example (x : Int) : Execution .allSettled [⟨.right,.fulfilled x⟩] .pending :=
  execution_iff.mpr rfl
example : Execution .allSettled [] .pending := execution_iff.mpr rfl
example : Execution .any [] .pending := execution_iff.mpr rfl
example (x y : Int) : ¬ Execution .any (reversed x y) .pending := by
  rw [execution_iff]
  change Answer.pending ≠ .winner x
  intro eq
  contradiction

example (x y : Int) : mixedCheckpoint .any (reversed x y) [] 1 = some (.winner x,1,none) :=
  by rfl'
example (x y : Int) : mixedCheckpoint .any [] (reversed x y) 1 = some (.pending,1,none) :=
  by rfl'
example (x y : Int) : mixedCheckpoint .any [⟨.right,.rejected y⟩] (reversed x y) 1 =
    some (.pending,1,none) := by rfl'
example (x y : Int) : mixedCheckpoint .allSettled (reversed x y) [] 2 =
    some (.snapshots (.fulfilled x) (.rejected y),0,some (.fromBig 2)) := by rfl'
example (x y : Int) : mixedCheckpoint .any [⟨.right,.rejected y⟩,⟨.left,.rejected x⟩]
    [⟨.right,.fulfilled x⟩] 2 = some (.aggregate x y,0,some (.fromBig 2)) := by rfl'
example (x y : Int) (later : List Signal) :
    MixedExecution .any [⟨.right,.fulfilled y⟩,⟨.left,.fulfilled x⟩] later (.winner x) :=
  (any_registration_order x y later).1
example (x y : Int) (later : List Signal) :
    MixedExecution .any [⟨.right,.fulfilled y⟩] (⟨.left,.fulfilled x⟩ :: later) (.winner y) :=
  (any_registration_order x y later).2.1

example (x y : Int) : mixedCheckpoint .race (reversed x y) [] 1 = some (.winner x,1,none) :=
  by rfl'
example (x y : Int) : mixedCheckpoint .race [] (reversed x y) 1 = some (.rejection y,1,none) :=
  by rfl'
example (x y : Int) : mixedCheckpoint .race [] (reversed x y) 2 = some (.rejection y,0,none) :=
  by rfl'
example (x y : Int) : mixedCheckpoint .all (reversed x y) [] 1 = some (.pending,1,none) :=
  by rfl'
example (x y : Int) : mixedCheckpoint .all [] (reversed x y) 1 = some (.rejection y,1,none) :=
  by rfl'
example (x y : Int) : mixedCheckpoint .all [] (reversed x y) 2 = some (.rejection y,0,none) :=
  by rfl'
example (x y : Int) :
    mixedCheckpoint .all [⟨.right,.fulfilled y⟩] [⟨.left,.fulfilled x⟩] 2 =
      some (.values x y,0,some (.fromBig 2)) := by rfl'
example (x y : Int) (later : List Signal) :
    Execution .all (⟨.right,.fulfilled y⟩ :: ⟨.left,.fulfilled x⟩ :: later) (.values x y) :=
  all_order .right y x later
example (x y : Int) (later : List Signal) :
    MixedExecution .all [⟨.right,.rejected y⟩,⟨.left,.rejected x⟩] later (.rejection x) :=
  (all_registration_order x y later).1
example (x y : Reply) (later : List Signal) :
    MixedExecution .race [⟨.right,y⟩] (⟨.left,x⟩ :: later) y.raceAnswer :=
  (race_registration_order x y later).2.1
example (x : Int) :
    Execution .all [⟨.right,.fulfilled x⟩,⟨.right,.rejected x⟩] .pending :=
  execution_iff.mpr rfl
example : MixedExecution .race [] [] .pending := mixed_execution_iff.mpr rfl

end ECMA.Promises.Deferred.Tests
