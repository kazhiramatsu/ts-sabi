import PromiseCombinatorsProperties

namespace ECMA.Promises.Combinators.Source.Tests
open _root_.Source Objects
open AsyncFunctions (Arithmetic Condition Comparison)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

private def ts (method items : String) (result := "bigint") := letters
  ("export function use(x: bigint): Promise<" ++ result ++ "> { return Promise." ++
    method ++ "([" ++ items ++ "]); }")
private def js (method items : String) := letters
  ("export function use(x) { return Promise." ++ method ++ "([" ++ items ++ "]); }")

private def allItems := "x, x < 0n ? Promise.reject(-x) : Promise.resolve(x + 1n), 3n * x"
private def settledItems := "Promise.resolve(x * x), Promise.reject(-x), x + 1n"
private def anyItems := "Promise.reject(x), x < 0n ? Promise.reject(x - 1n) : x + 1n"
private def raceItems := "x < 0n ? Promise.reject(x) : Promise.resolve(x + 1n), -x"

private def file (kind : Kind) (es : List Element) : File := ⟨letters "use",letters "x",kind,es⟩
private def arg : Arithmetic := .var (letters "x")
private def negative : Condition := .compare .lt arg (.big 0)
private def allFile := file .all [.plain arg,
  .branch negative (.reject (.neg arg)) (.resolve (.add arg (.big 1))),
  .plain (.mul (.big 3) arg)]
private def settledFile := file .allSettled [.resolve (.mul arg arg),.reject (.neg arg),
  .plain (.add arg (.big 1))]
private def anyFile := file .any [.reject arg,
  .branch negative (.reject (.sub arg (.big 1))) (.plain (.add arg (.big 1)))]
private def raceFile := file .race [
  .branch negative (.reject arg) (.resolve (.add arg (.big 1))),.plain (.neg arg)]

private theorem allPair :
    Corresponds (ts "all" allItems "bigint[]") (js "all" allItems) allFile := by
  apply readPair_iff.mp
  rfl'
private theorem settledPair :
    Corresponds (ts "allSettled" settledItems "PromiseSettledResult<bigint>[]")
      (js "allSettled" settledItems) settledFile := by
  apply readPair_iff.mp
  rfl'
private theorem anyPair : Corresponds (ts "any" anyItems) (js "any" anyItems) anyFile := by
  apply readPair_iff.mp
  rfl'
private theorem racePair : Corresponds (ts "race" raceItems) (js "race" raceItems) raceFile := by
  apply readPair_iff.mp
  rfl'

example : ProgramCorrect (ts "all" allItems "bigint[]") (js "all" allItems) := allPair.correct
example : ProgramCorrect (ts "allSettled" settledItems "PromiseSettledResult<bigint>[]")
    (js "allSettled" settledItems) := settledPair.correct
example : ProgramCorrect (ts "any" anyItems) (js "any" anyItems) := anyPair.correct
example : ProgramCorrect (ts "race" raceItems) (js "race" raceItems) := racePair.correct
example : ProgramCorrect (ts "race" "") (js "race" "") := by apply verify; rfl'

private def Shows (ts js : List Nat) (x : Int) (n : Nat) (answer : Answer) :=
  ∃ t cell, runFile (readTS ts) (letters "use") x = some t ∧
    runFile (readJS js) (letters "use") x = some t ∧
    Published (arena n) cell answer t.state ∧ t.state.jobs = []

example (x : Int) (h : 0 ≤ x) :
    Shows (ts "all" allItems "bigint[]") (js "all" allItems) x 3
      (.values [.plain x,.resolve (x+1),.plain (3*x)]) := by
  apply allPair.published
  simp [allFile,file,File.inputs,Element.eval,negative,arg,Effect.put,
    Condition.eval,Comparison.eval,Arithmetic.eval,Int.not_lt.mpr h]
  rfl

example (x : Int) (h : x < 0) :
    Shows (ts "all" allItems "bigint[]") (js "all" allItems) x 3 (.single (.reject (-x))) := by
  apply allPair.published
  simp [allFile,file,File.inputs,Element.eval,negative,arg,Effect.put,
    Condition.eval,Comparison.eval,Arithmetic.eval,h]
  rfl

example (x : Int) :
    Shows (ts "allSettled" settledItems "PromiseSettledResult<bigint>[]")
      (js "allSettled" settledItems) x 3 (.snapshots [.resolve (x*x),.reject (-x),.plain (x+1)]) := by
  apply settledPair.published
  simp [settledFile,file,File.inputs,Element.eval,arg,Effect.put,Arithmetic.eval,expected_snapshots]

example (x : Int) (h : 0 ≤ x) :
    Shows (ts "any" anyItems) (js "any" anyItems) x 2 (.single (.plain (x+1))) := by
  apply anyPair.published
  simp [anyFile,file,File.inputs,Element.eval,negative,arg,Effect.put,
    Condition.eval,Comparison.eval,Arithmetic.eval,Int.not_lt.mpr h]
  rfl

example (x : Int) (h : x < 0) :
    Shows (ts "any" anyItems) (js "any" anyItems) x 2
      (.aggregate [.reject x,.reject (x-1)]) := by
  apply anyPair.published
  simp [anyFile,file,File.inputs,Element.eval,negative,arg,Effect.put,
    Condition.eval,Comparison.eval,Arithmetic.eval,h]
  rfl

example (x : Int) :
    Shows (ts "race" raceItems) (js "race" raceItems) x 2
      (.single (if x < 0 then .reject x else .resolve (x+1))) := by
  apply racePair.published
  simp [raceFile,file,File.inputs,Element.eval,negative,arg,Effect.put,
    Condition.eval,Comparison.eval,Arithmetic.eval,expected_race]

example (x : Int) : ∃ t,
    runFile (readTS (ts "race" "")) (letters "use") x = some t ∧
    runFile (readJS (js "race" "")) (letters "use") x = some t ∧
    PendingForever (arena 0) t := by
  have pair : Corresponds (ts "race" "") (js "race" "") (file .race []) :=
    readPair_iff.mp (by rfl')
  exact pair.empty_race rfl rfl x

example (x : Int) :
    Shows (ts "all" "" "bigint[]") (js "all" "") x 0 (.values []) := by
  have pair : Corresponds (ts "all" "" "bigint[]") (js "all" "") (file .all []) :=
    readPair_iff.mp (by rfl')
  exact pair.published (x := x) (answer := .values []) rfl
example (x : Int) :
    Shows (ts "allSettled" "" "PromiseSettledResult<bigint>[]")
      (js "allSettled" "") x 0 (.snapshots []) := by
  have pair : Corresponds (ts "allSettled" "" "PromiseSettledResult<bigint>[]")
      (js "allSettled" "") (file .allSettled []) := readPair_iff.mp (by rfl')
  exact pair.published (x := x) (answer := .snapshots []) rfl
example (x : Int) : Shows (ts "any" "") (js "any" "") x 0 (.aggregate []) := by
  have pair : Corresponds (ts "any" "") (js "any" "") (file .any []) :=
    readPair_iff.mp (by rfl')
  exact pair.published (x := x) (answer := .aggregate []) rfl

example : ProgramCorrect (ts "any" "Promise.reject<bigint>(x), Promise.resolve<bigint>(-x)")
    (js "any" "Promise.reject(x), Promise.resolve(-x)") := by apply verify; rfl'
example : ProgramCorrect (ts "race" "x <= 0n && x !== -1n ? (x - -1n) : -x")
    (js "race" "x <= 0n && x !== -1n ? (x - -1n) : -x") := by apply verify; rfl'

private def observed (text : List Nat) (x : Int) := do
  let t ← runFile (readJS text) (letters "use") x
  t.state.promises t.frame.arena.target

example : observed (js "all" allItems) (-340282366920938463463374607431768211457) =
    some (.rejected (.thrown (.big 340282366920938463463374607431768211457))) := by rfl'
example : observed (js "race" raceItems) 340282366920938463463374607431768211457 =
    some (.fulfilled (.big 340282366920938463463374607431768211458)) := by rfl'
example : (runFile (readJS (js "any" anyItems)) (letters "missing") 0).isSome = false := by rfl'
example : (Key.index 4294967294).arrayIndex = some 4294967294 := Key.arrayIndex_index (by decide)
example : (Key.index 4294967295).arrayIndex = none := Key.arrayIndex_overflow .refl

-- Mismatched output, missing declarations and effectful expressions fail closed.
example : ¬ ProgramCorrect (ts "race" "x,-x") (js "race" "-x,x") := by
  rw [← program_iff]; intro h; exact Bool.false_ne_true (by exact h)
example : readPair (ts "any" "x") (js "race" "x") = none := by rfl'
example : readPair (ts "race" "Promise.resolve(x)") (js "race" "x") = none := by rfl'
example : readPair (ts "race" raceItems) (js "race" "x < 0n ? Promise.reject(x) : x, -x") =
    none := by rfl'
example : readPair (ts "any" "x") (letters "export function f(x) { return Promise.any([x]); }") =
    none := by rfl'
example : readTS (ts "race" "x" "number") = none := by rfl'
example : readTS (ts "all" "x") = none := by rfl'
example : readTS (ts "allSettled" "x" "bigint[]") = none := by rfl'
example : readTS (ts "any" "Promise.reject<string>(x)") = none := by rfl'
example : readJS (js "race" "Promise.resolve<bigint>(x)") = none := by rfl'
example : readJS (js "race" "Promise.resolve(x,x)") = none := by rfl'
example : readJS (js "race" "Promise.resolve(Promise.resolve(x))") = none := by rfl'
example : readJS (js "race" "x,,x") = none := by rfl'
example : readJS (js "race" "...[x]") = none := by rfl'
example : readJS (js "race" "[x]") = none := by rfl'
example : readJS (js "race" "x--") = none := by rfl'
example : readJS (js "race" "--x") = none := by rfl'
example : readJS (js "race" "x - -1") = none := by rfl'
example : readJS (js "race" "x / 0n") = none := by rfl'
example : readJS (js "race" "x < = 0n ? x : -x") = none := by rfl'
example : readJS (js "race" "x ? x : -x") = none := by rfl'
example : readJS (js "race" "other") = none := by rfl'
example : readJS (js "race" "new Promise(f)") = none := by rfl'
example : readJS (js "race" "{ then() {} }") = none := by rfl'
example : readJS (js "race" "x; throw x") = none := by rfl'
example : readJS (js "all" "x" ++ letters "export function f() {}") = none := by rfl'
example : readJS (letters "export function use(Promise) { return Promise.race([]); }") =
    none := by rfl'
example : readJS (letters "export function Promise(x) { return Promise.race([x]); }") =
    none := by rfl'
example : readJS (letters "export async function use(x) { return Promise.race([x]); }") =
    none := by rfl'
example : readJS (letters "export function use(x) { return
    Promise.race([x]); }") = none := by rfl'
example : readJS (letters "export function use(x) { return Promise.any([x]).then(f); }") =
    none := by rfl'

end ECMA.Promises.Combinators.Source.Tests
