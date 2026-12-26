import AsyncArrayCustomClose
import AsyncArrayFindLaw

namespace ECMA.AsyncArrayFind.Tests
open Objects
set_option maxRecDepth 18000

private def sample (mode : ExitMode) (xs : List Int) (jobs : Nat) :=
  (execute xs mode (fun x => x > 0) (-1) jobs).map fun (p,t) =>
    let out := match t.world.promises p with
      | some (.fulfilled (.prim (.big y))) => some y
      | _ => none
    (out,AsyncArrayFold.index t.world.heap,closeCount xs.length t,t.nextTag,t.world.jobs.length)

example : sample .viaBreak [] 2 = some (some (-1),some 1,0,2,0) := by rfl'
example : sample .viaReturn [-5,0] 6 = some (some (-1),some 3,0,6,0) := by rfl'
example : sample .viaReturn [5,6,7] 2 = some (none,some 1,1,3,1) := by rfl'
example : sample .viaReturn [5,6,7] 3 = some (some 5,some 1,1,3,0) := by rfl'
example : sample .viaReturn [5,6,7] 4 = none := by rfl'
example : sample .viaBreak [0,-1,4,9] 6 = some (none,some 3,1,7,1) := by rfl'
example : sample .viaBreak [0,-1,4,9] 7 = some (some 4,some 3,1,7,0) := by rfl'
example : sample .viaBreak [0,-1,4,9] 8 = none := by rfl'

example (mode : ExitMode) (x : Int) (xs : List Int) (d : Int) :
    Execution (x :: xs) mode (fun _ => true) d x :=
  total (x :: xs) mode (fun _ => true) d

example (mode : ExitMode) (xs : List Int) (d : Int) :
    Execution xs mode (fun _ => false) d d := by
  rw [execution_iff,output]
  rw [List.find?_eq_none.mpr (by simp)]
  rfl

example (mode : ExitMode) (x y : Int) : Custom.report x y .callThrows mode =
    some (AsyncArrayFold.base 2,some (.rejected (.thrown (.big 23))),[],3,
      [(20,10),(21,11),(22,11),(23,11)]) := Custom.first_match ..

example (mode : ExitMode) (x y : Int) : Custom.report x y .getThrows mode =
    some (AsyncArrayFold.base 2,some (.rejected (.thrown (.big 22))),[],3,
      [(20,10),(21,11),(22,11)]) := Custom.first_match ..

example (mode : ExitMode) (x y : Int) : Custom.report x y .valueRejects mode =
    some (AsyncArrayFold.base 2,some (.rejected (.thrown (.big 27))),[],4,
      [(20,10),(21,11),(22,11),(23,11),(25,24),(26,24)]) := Custom.first_match ..

example (mode : ExitMode) (x y : Int) : Custom.report x y .unfinished mode =
    some (AsyncArrayFold.base 2,some (.fulfilled (.big x)),[],4,
      [(20,10),(21,11),(22,11),(23,11),(25,24),(26,24)]) := Custom.first_match ..

-- If the predicate can only select the fallback then it is equivalent
-- to a predicate which never matches, even though the timings differ.
example (xs : List Int) (d : Int) :
    output xs (· == d) d = output xs (fun _ => false) d := by
  refine complete_histories rfl ?_ ?_ xs
  · intro x
    by_cases eq : x = d <;> simp [output,eq]
  · intro x
    simp [output]

example : turns [0] (· == 0) = 3 ∧ turns [0] (fun _ => false) = 4 := by decide

end ECMA.AsyncArrayFind.Tests
