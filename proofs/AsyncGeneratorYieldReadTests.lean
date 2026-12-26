import AsyncGeneratorYieldRead

namespace ECMA.AsyncGenerators.Yields.Tests
open Objects Source
open Generators (Reply)
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private def ts (body : String) (post := "value === x") := letters
  ("export async function* values(x: bigint): AsyncGenerator<bigint, bigint, bigint> { " ++ body ++
    " } function values_yields(x: bigint, value: bigint): boolean { return " ++ post ++ "; }")
private def js (body : String) (post := "value === x") := letters
  ("export async function* values(x) { " ++ body ++
    " } function values_yields(x, value) { return " ++ post ++ "; }")

private def main := "try { yield await x; yield x + 1n; return await (x - 2n); }
  finally { yield await (2n + x); }"
private def broken := "try { yield await x; yield x + 1n; return await (x - 2n); }
  finally { yield await (x * x); }"
private def range := "x <= value && value <= x + 2n"

private def file : File :=
  ⟨letters "values",letters "x",
    .protect
      (.emit (.awaited (.bigint .input))
        (.emit (.bigint (.add .input (.big 1))) (.ret (.awaited (.bigint (.sub .input (.big 2)))))))
      (.emit (.awaited (.bigint (.add (.big 2) .input))) .done) .done,
    letters "x",letters "value",
    .and (.compare .le (.var (letters "x")) (.var (letters "value")))
      (.compare .le (.var (letters "value")) (.add (.var (letters "x")) (.big 2)))⟩

private theorem pair : Corresponds (ts main range) (js main range) file :=
  readPair_iff.mp (by rfl')

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts main range) (js main range) := by
  apply pair.correct.mpr
  intro x
  simp [file,Source.letters,File.judge,File.output,File.args,erase,strip,Generators.Yields.summary,
    Generators.Yields.Summary.emit,Generators.Yields.Summary.thenDo,Generators.Yields.Summary.protect,
    Generators.Arithmetic.eval,AsyncFunctions.Arithmetic.eval,AsyncFunctions.Condition.eval,
    AsyncFunctions.Comparison.eval,Effect.put] <;> grind

example : check (ts main range) (js main range) (-340282366920938463463374607431768211457) =
    some true := program_iff.mp valid _
example : ¬ ProgramCorrect (ts broken range) (js broken range) := by
  apply failed_at (-2)
  rfl'
example : check (ts broken range) (js broken range) 2 = some true := by rfl'
example : check (ts broken range) (js broken range) 340282366920938463463374607431768211457 =
    some false := by rfl'

private def N : Command := .request (.next .undef)
private def R (n : Int) : Command := .request (.return (.big n))
private def T (n : Int) : Command := .request (.throw (.big n))
private def shown (n : Int) : Reply := .ok ⟨.big n,false⟩
private def ended (v : Val) : Reply := .ok ⟨v,true⟩
private def failed (n : Int) : Reply := .error (.thrown (.big n))

private def snapshot (reading : Option File) (x : Int) (cmds : List Command) (n : Nat) :=
  (runFile reading (letters "values") x (cmds ++ List.replicate n .job)).map fun t =>
    (t.history.map Response.reply,t.phase.queue.map (fun e => e.pair.promise))

-- An explicit await in yield needs another job before a value is visible.
example (x n : Int) : snapshot (readTS (ts main range)) x [N,T n,N] 0 = some ([],[1,4,6]) := by
  rw [pair.1]; rfl'
example (x n : Int) : snapshot (readJS (js main range)) x [N,T n,N] 1 = some ([],[1,4,6]) := by
  rw [pair.2]; rfl'
example (x n : Int) : snapshot (some file) x [N,T n,N] 2 = some ([shown x],[4,6]) := by rfl'
example (x n : Int) : snapshot (some file) x [N,T n,N] 3 = some ([shown x],[4,6]) := by rfl'
example (x n : Int) : snapshot (some file) x [N,T n,N] 4 =
    some ([shown x,shown (2+x),failed n],[]) := by rfl'
example (x n : Int) : snapshot (some file) x [N,.job,.job,T n,.job,N] 1 =
    some ([shown x,shown (2+x),failed n],[]) := by rfl'

-- AwaitReturn delays cleanup relative to throw. A second interruption
-- while yielding from finally can supersede the original exception.
example (x n : Int) : snapshot (some file) x [N,R n,N] 4 = some ([shown x],[4,6]) := by rfl'
example (x n : Int) : snapshot (some file) x [N,R n,N] 5 =
    some ([shown x,shown (2+x),ended (.big n)],[]) := by rfl'
example (x n m : Int) : snapshot (some file) x [N,T n,R m] 5 =
    some ([shown x,shown (2+x),ended (.big m)],[]) := by rfl'
example (x n m : Int) : snapshot (some file) x [N,R n,T m] 5 =
    some ([shown x,shown (2+x),failed m],[]) := by rfl'
example (x : Int) : snapshot (some file) x [N,N,N,N] 7 =
    some ([shown x,shown (x+1),shown (2+x),ended (.big (x-2))],[]) := by rfl'
example (x n : Int) : snapshot (some file) x [T n,N] 0 =
    some ([failed n,ended .undef],[]) := by rfl'
example (x n : Int) : snapshot (some file) x [R n,N] 1 =
    some ([ended (.big n),ended .undef],[]) := by rfl'
example (x n : Int) : snapshot (some file) x [N,T n,N] 5 = none := by rfl'

private def promises (x n : Int) (steps : Nat) :=
  (runFile (some file) file.name x ([N,T n,N] ++ List.replicate steps .job)).map fun t =>
    ([1,4,6].map t.world.promises,(t.world.heap 2).own valueKey,(t.world.heap 5).own doneKey)

example (x n : Int) : promises x n 2 = some
    ([some (.fulfilled (.ref 2)),some (.pending []),some (.pending [])],
      some {kind := .data (.big x) true},none) := by rfl'
example (x n : Int) : promises x n 4 = some
    ([some (.fulfilled (.ref 2)),some (.fulfilled (.ref 5)),some (.rejected (.thrown (.big n)))],
      some {kind := .data (.big x) true},some {kind := .data (.bool false) true}) := by rfl'

-- A canonical run with no successful yield fails even for a true postcondition.
private def empty := "return await x;"
private def partialYield := "if (x) { yield await x; } return x;"
example : ¬ ProgramCorrect (ts empty "true") (js empty "true") := by apply failed_at 0; rfl'
example : ¬ ProgramCorrect (ts partialYield) (js partialYield) := by apply failed_at 0; rfl'
example : check (ts partialYield) (js partialYield) (-1) = some true := by rfl'
example : check (ts "throw await x;") (js "throw await x;") 3 = some false := by rfl'
example : snapshot (readJS (js broken range)) (-2) [N,T 0,N] 4 =
    some ([shown (-2),shown 4,failed 0],[]) := by rfl'

private def received := "const sent = yield await x; return await sent;"
example : check (ts received) (js received) 0 = some true := by rfl'
example (x : Int) : snapshot (readJS (js received)) x [N,.request (.next (.prim (.sym 3)))] 4 =
    some ([shown x,ended (.prim (.sym 3))],[]) := by rfl'
example (x : Int) : snapshot (readJS (js "return yield await x;")) x [N,.request (.next (.prim .null))]
    3 = some ([shown x,ended (.prim .null)],[]) := by rfl'
example : check (ts "try { throw await x; } finally { yield x; }")
    (js "try { throw await x; } finally { yield x; }") 4 = some true := by rfl'
example : check (ts "yield x; return -x;") (js "yield x; return -x;") 7 = some true := by rfl'

-- Even with the same summary, mode and explicit awaits must match exactly.
private def plain := "yield x; return x;"
private def syncTS := letters "export function* values(x: bigint): Generator<bigint,bigint,bigint> {
  yield x; return x; } function values_yields(x: bigint,value: bigint): boolean { return value === x; }"
private def syncJS := letters "export function* values(x) { yield x; return x; }
  function values_yields(x, value) { return value === x; }"
example : (Generators.Yields.readPair syncTS syncJS).isSome = true := by rfl'
example : (readPair (ts plain) (js plain)).isSome = true := by rfl'
example : readPair (ts plain) syncJS = none := by rfl'
example : readPair syncTS (js plain) = none := by rfl'
example : Generators.Yields.readPair syncTS (js plain) = none := by rfl'
example : Generators.Yields.readPair (ts plain) syncJS = none := by rfl'
example : readPair (ts "yield await x; return x;") (js plain) = none := by rfl'
example : readPair (ts plain) (js "yield x; return await x;") = none := by rfl'
example : readPair (ts main range) (js broken range) = none := by rfl'
example : readPair (ts main range) (js main "true") = none := by rfl'
example : readJS (js "const sent = yield x; yield await sent; return x;") = none := by rfl'
example : readJS (js "const sent = yield x; if (await sent) { yield x; } return x;") = none := by rfl'
example : readJS (js "yield* x; return x;") = none := by rfl'
example : readJS (js "yield
    await x; return x;") = none := by rfl'
example : readJS (js plain "value === await x") = none := by rfl'
example : readJS (js plain "value === other") = none := by rfl'
example : readJS (js main range ++ letters "export function f() {}") = none := by rfl'
example : readJS (letters "export async function* values(x) { yield x; return x; }") = none := by rfl'
example : readJS (letters "export async
function* values(x) { yield x; return x; }
function values_yields(x, y) { return true; }") = none := by rfl'
example : readJS (letters "export async function* values(x) { yield x; return x; }
function values_ensures(x, y) { return true; }") = none := by rfl'
example : readJS (letters "export async function* values(x) { yield x; return x; }
function other_yields(x, y) { return true; }") = none := by rfl'

end ECMA.AsyncGenerators.Yields.Tests
