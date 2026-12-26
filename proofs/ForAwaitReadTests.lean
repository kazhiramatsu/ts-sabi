import ForAwaitFirst

namespace ECMA.ForAwait.ReadTests
open Objects Source
open AsyncFunctions (Arithmetic Condition Comparison)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

-- Snapshots of async/forAwait.ts and the ESNext output of tsc-rs.
private def source := letters "export async function use(xs: AsyncIterable<bigint>): Promise<bigint> {
    for await (const x of xs) {
        if (x < 0n) { throw x; }
        return x + 1n;
    }
    return 0n;
}
"
private def emitted := letters "export async function use(xs) {
    for await (const x of xs) {
        if (x < 0n) {
            throw x;
        }
        return x + 1n;
    }
    return 0n;
}
"

private def target : File :=
  let x := Arithmetic.var (letters "x")
  ⟨letters "use", letters "xs", letters "x",
    .test (.compare .lt x (.big 0)) (.raise x) (.ret (.add x (.big 1))), .big 0⟩

private theorem pair : Corresponds source emitted target := by
  apply readPair_iff.mp
  rfl'

example : ProgramCorrect source emitted := by
  apply verify
  rfl'

example (cfg : Config) (sourceRef : Ref) (pulls jobs : Nat) (state : AsyncFunctions.State) :
    runFile (readTS source) (letters "use") cfg sourceRef pulls jobs state =
    runFile (readJS emitted) (letters "use") cfg sourceRef pulls jobs state :=
  pair.run_eq _ _ _ _ _ _

example (cfg : Config) (c : GeneratorDelegate.Cursor) (n m : Nat) :
    loop cfg ⟨c,false⟩ target.visit target.finish (n+1) () =
    loop cfg ⟨c,false⟩ target.visit target.finish (m+1) () :=
  File.one_native_pull rfl cfg c n m

private theorem negative (x : Int) (lt : x < 0) : target.decideAt x = .raised x := by
  simp [target, File.decideAt, Statement.eval, Arithmetic.eval, Condition.eval,
    Comparison.eval, Effect.put, lt]

private theorem positive (x : Int) (le : 0 ≤ x) : target.decideAt x = .returned (x+1) := by
  simp [target, File.decideAt, Statement.eval, Arithmetic.eval, Condition.eval,
    Comparison.eval, Effect.put, Int.not_lt.mpr le]

-- The implementation's throw remains observable after rejecting cleanup.
example (x err : Int) (lt : x < 0) :
    First.runText (readJS emitted) (letters "use") (.rejection err) (some x) 2 =
      some ⟨some (.rejected (.thrown (.big x))), [20,21,22,23], true, 2, []⟩ :=
  (pair.first (negative x lt) (.rejection err)).2

-- A successful return is replaced by the cleanup failure.
example (x err : Int) (le : 0 ≤ x) :
    First.runText (readTS source) (letters "use") (.rejection err) (some x) 2 =
      some ⟨some (.rejected (.thrown (.big err))), [20,21,22,23], true, 2, []⟩ :=
  (pair.first (positive x le) (.rejection err)).1

example (x : Int) (le : 0 ≤ x) :
    First.runText (readJS emitted) (letters "use") .normal (some x) 2 =
      some ⟨some (.fulfilled (.big (x+1))), [20,21,22,23], true, 2, []⟩ :=
  (pair.first (positive x le) .normal).2

example (x : Int) (le : 0 ≤ x) :
    First.runText (readJS emitted) (letters "use") .primitive (some x) 2 =
      some ⟨some (.rejected (.error .typeError)), [20,21,22,23], true, 2, []⟩ :=
  (pair.first (positive x le) .primitive).2

example (mode : First.Closing) :
    First.runText (readTS source) (letters "use") mode none 1 =
      some ⟨some (.fulfilled (.big 0)), [20,21], false, 1, []⟩ := by
  rw [pair.1]
  exact First.by_name target mode none

private def ts (body : String) := letters ("export async function use(xs: AsyncIterable<bigint>)" ++
  ": Promise<bigint> { for await (const x of xs) { " ++ body ++ " } return 7n; }")
private def js (body : String) := letters
  ("export async function use(xs) { for await (const x of xs) { " ++ body ++ " } return 7n; }")

private def filter := "if (x < 0n) { continue; } else { return x; }"
example : ProgramCorrect (ts filter) (js filter) := by
  apply verify
  rfl'

example : First.runText (readJS (js filter)) (letters "use") (.callError 900) (some (-2)) 2 =
    some ⟨some (.fulfilled (.big 7)), [20,21,21], false, 2, []⟩ := by rfl'
example : First.runText (readJS (js "break;")) (letters "use") (.callError 900) (some (-2)) 1 =
    some ⟨some (.rejected (.thrown (.big 900))), [20,21,22,23], true, 1, []⟩ := by rfl'
example : First.runText (readJS (js "break;")) (letters "use") .absent (some 0) 1 =
    some ⟨some (.fulfilled (.big 7)), [20,21,22], false, 1, []⟩ := by rfl'

example : ¬ ProgramCorrect (ts "return x;") (js "throw x;") := by
  rw [program_iff]
  exact Bool.false_ne_true
example : readPair (ts "continue;") (js "break;") = none := by rfl'
example : readPair (ts "return x;") (js "return x + 1n;") = none := by rfl'
example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS (js "return\nx;") = none := by rfl'
example : readJS (js "throw\nx;") = none := by rfl'
example : readJS (js "return xs;") = none := by rfl'
example : readJS (js "return x / 0n;") = none := by rfl'
example : readJS (js "return x; mutate();") = none := by rfl'
example : readJS (js "break outer;") = none := by rfl'
example : readJS (js "if (x) { break; } continue;") = none := by rfl'
example : readJS (js "throw x;" ++ letters "function extra() {}") = none := by rfl'
example : readJS (letters "export async function use(xs) {
    for (const x of xs) { return x; } return 0n;
}") = none := by rfl'
example : readJS (letters "export async function use(xs) {
    for await (const xs of xs) { return xs; } return 0n;
}") = none := by rfl'
example : readJS (letters "export async function use(xs) {
    for await (const x of ys) { return x; } return 0n;
}") = none := by rfl'
example : readJS (letters "export async function use(xs) {
    for await (const x of xs) { return x; } return x;
}") = none := by rfl'
example : readTS (letters "export async function use(xs: AsyncIterable<number>): Promise<bigint> {
    for await (const x of xs) { return x; } return 0n;
}") = none := by rfl'

end ECMA.ForAwait.ReadTests
