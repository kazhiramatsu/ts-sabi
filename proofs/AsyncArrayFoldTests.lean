import AsyncArrayFoldRun

namespace ECMA.AsyncArrayFold.Tests
open Objects
open GeneratorDelegate (doneKey valueKey)

-- Status of the returned promise, number of next calls, allocated
-- suspension tags, pending jobs, and the current sync iterator result.
private def snapshot (xs : List Int) (jobs : Nat) :
    Option (Option Int × Nat × Nat × Nat × Option Int) := do
  let (p,s) ← execute xs (fun a x => 10*a+x) 0 jobs
  let status ← match s.world.promises p with
    | some (.pending []) => some none
    | some (.fulfilled (.prim (.big n))) => some (some n)
    | _ => none
  let count ← index s.world.heap
  _root_.guard (cursorCalls s == (20,10) :: List.replicate count (21,11))
  let obj := s.world.heap (raw (count-1))
  let some ⟨.data (.prim (.bool done)) true,true,true⟩ := obj.own doneKey | none
  let some ⟨.data (.prim v) true,true,true⟩ := obj.own valueKey | none
  let item ← match done,v with
    | true,.undef => some none
    | false,.big x => some (some x)
    | _,_ => none
  return (status,count,s.nextTag,s.world.jobs.length,item)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

example : snapshot [] 0 = some (none,1,2,1,none) := by rfl'
example : snapshot [] 1 = some (none,1,2,1,none) := by rfl'
example : snapshot [] 2 = some (some 0,1,2,0,none) := by rfl'
example : snapshot [] 3 = none := by rfl'
example : snapshot [3,5,-2] 0 = some (none,1,2,1,some 3) := by rfl'
example : snapshot [3,5,-2] 1 = some (none,1,2,1,some 3) := by rfl'
example : snapshot [3,5,-2] 2 = some (none,2,4,1,some 5) := by rfl'
example : snapshot [3,5,-2] 4 = some (none,3,6,1,some (-2)) := by rfl'
example : snapshot [3,5,-2] 6 = some (none,4,8,1,none) := by rfl'
example : snapshot [3,5,-2] 7 = some (none,4,8,1,none) := by rfl'
example : snapshot [3,5,-2] 8 = some (some 348,4,8,0,none) := by rfl'
example : snapshot [3,5,-2] 9 = none := by rfl'

example (xs : List Int) (a : Int) :
    Execution xs (fun prev x => prev + x) a (xs.foldl (· + ·) a) := total ..

example (x y z : Int) : Execution [x,y,z] (fun a b => 10*a+b) 0 (100*x+10*y+z) := by
  rw [execution_iff,List.foldl_cons,List.foldl_cons,List.foldl_cons,List.foldl_nil]
  omega

example (xs : List Int) (step : Int → Int → Int) (a : Int) :
    ∃ t seen, execute xs step a (turns xs.length) = some (base xs.length,t) ∧
      seen.length = turns xs.length ∧ Promises.QueueTrace (config xs).host
        (initial xs.length).world seen t.world := (total xs step a).fifo

example (n : Nat) : 21 < raw n ∧ raw n < wrapper n (n+1) ∧ wrapper n (n+1) < base n :=
  references .refl .refl
example (i j : Nat) (ne : i ≠ j) : raw i ≠ raw j := mt raw_unique.mp ne
example (i j n : Nat) (ne : i ≠ j) : wrapper n i ≠ wrapper n j := mt wrapper_unique.mp ne

end ECMA.AsyncArrayFold.Tests
