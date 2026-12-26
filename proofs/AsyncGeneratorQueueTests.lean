import AsyncGeneratorQueueContract

namespace AsyncGeneratorQueueTests
open ECMA.AsyncGenerators.Queued
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

-- The wrapper returns Promise<IteratorResult>[] immediately. Its
-- _responses contract receives the ordered PromiseSettledResult[]
-- obtained by observing the promises after the queue has drained.
private def program (typed : Bool) (requests post : String) (count : String := "3")
    (producer := "try{const y=yield await x;return y;}finally{yield x+1n;}") :=
  let param := if typed then "x:bigint" else "x"
  let gen := if typed then ":AsyncGenerator<bigint,bigint,bigint>" else ""
  let result := if typed then ":Promise<IteratorResult<bigint,bigint>>[]" else ""
  let noticed := if typed then ":PromiseSettledResult<IteratorResult<bigint,bigint>>[]" else ""
  let bool := if typed then ":boolean" else ""
  Source.letters ("async function* items(" ++ param ++ ")" ++ gen ++ "{" ++ producer ++ "}" ++
    "export function queue(" ++ param ++ ")" ++ result ++ "{const i=items(x);return [" ++
    requests ++ "];}function queue_responses(" ++ param ++ ",r" ++ noticed ++ ")" ++ bool ++
    "{return r.length===" ++ count ++ "&&" ++ post ++ ";}")

private def head := "r[0].status==='fulfilled'&&r[0].value.done===false&&r[0].value.value===x&&"
private def cleanup := "r[1].status==='fulfilled'&&r[1].value.done===false&&r[1].value.value===x+1n&&"
private def returned := "r[2].status==='fulfilled'&&r[2].value.done===true&&r[2].value.value===x+2n"
private def rejected := "r[2].status==='rejected'&&r[2].reason===x+2n"
private def calls := "i.next(),i.return(x+2n),i.next()"
private def result := head ++ cleanup ++ returned
private def normal (typed : Bool) := program typed "i.next(),i.next(x+2n),i.next()" result
private def closing (typed : Bool) := program typed calls result
private def failing (typed : Bool) := program typed "i.next(),i.throw(x+2n),i.next()" (head ++ cleanup ++ rejected)
private def wrong (typed : Bool) := program typed calls (head ++
  "r[1].status==='fulfilled'&&r[1].value.done===true&&r[1].value.value===x+2n&&" ++ returned)

example : ProgramCorrect (normal true) (normal false) := by
  apply verify
  · rfl'
  · intro x
    rw [File.judge,decide_eq_true_eq]
    rfl'

example : ProgramCorrect (closing true) (closing false) := by
  apply verify
  · rfl'
  · intro x
    rw [File.judge,decide_eq_true_eq]
    rfl'

example : ProgramCorrect (failing true) (failing false) := by
  apply verify
  · rfl'
  · intro x
    rw [File.judge,decide_eq_true_eq]
    rfl'

private theorem obtained : actual (wrong true) (wrong false) 0 1 = some (.fulfilled false (some 1)) := by rfl'
private theorem expected : claimed (wrong true) (wrong false) 0 1 = some (.fulfilled true (some 2)) := by rfl'
example : ¬ ProgramCorrect (wrong true) (wrong false) := (wrong_at obtained expected (by decide)).1
example : ∃ f, Corresponds (wrong true) (wrong false) f ∧
    VisibleAt (wrong true) (wrong false) f 0 1 (.fulfilled false (some 1)) ∧
    (f.required 0)[1]? = some (.fulfilled true (some 2)) :=
  (wrong_at obtained expected (by decide)).2

example : readPair (normal true) (closing false) = none := by decide +kernel
example : readPair (closing true) (wrong false) = none := by decide +kernel
example : readJS (program false "" "true" "0") = none := by decide +kernel
#guard readJS (program false "i.next(x,0n),i.return(x+2n),i.next()" result) = none
#guard readJS (program false "i.next(),i.return(),i.next()" result) = none
#guard readJS (program false "i.next(),i.throw(),i.next()" result) = none
#guard readJS (program false "i.next(),j.return(x),i.next()" result) = none
#guard readJS (program false "i.next(),i.stop(x),i.next()" result) = none
#guard readJS (program false calls result "2") = none
#guard readJS (program false calls (head ++ cleanup ++ "true")) = none
#guard readJS (program false calls (head ++ head ++ returned)) = none
#guard readJS (program false calls (head ++ cleanup ++ "r[2].status==='fulfilled'&&r[2].value.done===true")) = none
#guard readJS (program false calls (head ++ cleanup ++ "r[2].status==='rejected'&&r[2].value===x+2n")) = none

end AsyncGeneratorQueueTests
