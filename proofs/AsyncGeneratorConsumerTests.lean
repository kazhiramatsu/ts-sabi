import AsyncGeneratorConsumerLaws

namespace ECMA.AsyncGenerators.Consumer.Tests
open Objects Source
open Generators (Reply)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def producer := "try { yield await x; yield x + 1n; return x; }
  finally { yield await (x + 2n); }"
private def wrong := "try { yield await x; yield x + 1n; return x; }
  finally { yield await (x * x); }"
private def sum := "let total = 0n; for await (const v of values(x)) { total += v; } return total;"
private def post := "result === 3n * x + 3n"

private def ts (gen := producer) (consumer := sum) (claim := post) (next := "undefined") :=
  letters ("async function* values(x: bigint): AsyncGenerator<bigint,bigint," ++ next ++ "> {" ++
    gen ++ "} export async function sum(x: bigint): Promise<bigint> {" ++ consumer ++
    "} function sum_ensures(x: bigint, result: bigint): boolean {return " ++ claim ++ ";}")
private def js (gen := producer) (consumer := sum) (claim := post) :=
  letters ("async function* values(x) {" ++ gen ++ "} export async function sum(x) {" ++ consumer ++
    "} function sum_ensures(x, result) {return " ++ claim ++ ";}")

private def file : File :=
  ⟨⟨letters "values",letters "x",
    .protect
      (.emit (.awaited (.bigint .input))
        (.emit (.bigint (.add .input (.big 1))) (.ret (.bigint .input))))
      (.emit (.awaited (.bigint (.add .input (.big 2)))) .done) .done⟩,
    letters "sum",letters "x",some (letters "total"),.big 0,letters "v",
    .assign (.add (.var (letters "total")) (.var (letters "v"))) .done,
    .var (letters "total"),none,letters "x",letters "result",
    .compare .eq (.var (letters "result")) (.add (.mul (.big 3) (.var (letters "x"))) (.big 3))⟩

private theorem pair : Corresponds (ts producer) (js producer) file := readPair_iff.mp (by rfl')

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts producer) (js producer) := by
  apply pair.correct.mpr
  intro x
  simp [file,letters,File.judge,File.output,File.locals,File.args,File.policy,File.scope,File.init,
    File.fallback,output,evaluate,Statement.eval,recover,Generators.Code.body,Generators.Operand.eval,
    Generators.Arithmetic.eval,Generators.Body.done,Generators.Body.ret,Generators.Body.yield,
    Generators.Body.tryFinally,Generators.Body.followedBy,Generators.Body.restore,Generators.Body.bindExit,
    Val.big,Val.undef,AsyncFunctions.Arithmetic.eval,AsyncFunctions.Condition.eval,
    AsyncFunctions.Comparison.eval,Effect.put] <;> grind

example : check (ts producer) (js producer) (-340282366920938463463374607431768211457) =
    some true := program_iff.mp valid _
example : ¬ ProgramCorrect (ts wrong) (js wrong) := by apply failed_at (-2); rfl'
example : check (ts wrong) (js wrong) 2 = some true := by rfl'
example : ∃ f ns t result, Corresponds (ts wrong) (js wrong) f ∧
    Execution (ts wrong) (js wrong) f (-2) ns t ∧ Settled t result ∧ f.Violated (-2) result :=
  counterexample (by rfl')

private def result (reading : Option File) (x : Int) (ns : List Nat) :=
  (runFile reading (letters "sum") x ns).map fun t => t.world.promises 1
private def success (n : Int) : Option (Option Promises.Status) := some (some (.fulfilled (.big n)))
private def failure (n : Int) : Option (Option Promises.Status) :=
  some (some (.rejected (.thrown (.big n))))

-- The counts omit the single consumer resume for each request.
-- The fourth next call completes the saved return synchronously.
example (x : Int) : result (readJS (js producer)) x [2,1,3,0] = success (3*x+3) := by
  rw [pair.2,show 3*x+3 = 0 + x + (x+1) + (x+2) by omega]
  rfl'
example (x : Int) : result (readTS (ts producer)) x [1,1,3,0] = none := by rw [pair.1]; rfl'
example (x : Int) : result (some file) x [3,1,3,0] = none := by rfl'
example (x : Int) : result (some file) x [2,1,3] = none := by rfl'
example (x : Int) : result (some file) x [2,1,3,0,0] = none := by rfl'
example : result (readJS (js wrong)) (-2) [2,1,3,0] = success 1 := by rfl'
example (x : Int) : runFile (some file) (letters "values") x [2,1,3,0] = none := by rfl'

private def first := "for await (const v of values(x)) { return v; } return 0n;"
private def stop := "for await (const v of values(x)) { break; } return 7n;"
private def raise := "for await (const v of values(x)) { throw v - 3n; } return 0n;"
private def cleanup := "try { yield await x; return x; } finally {
  yield await (x + 1n); throw await (x + 2n); }"
private def rejected := "try { yield await x; return x; } finally { throw await (x + 2n); }"
private def same := "result === x"

-- One close can leave a suspended generator. It does not read the
-- cleanup value or issue an additional next to exhaust the generator.
example (x : Int) : result (readJS (js cleanup first)) x [2,3] = success x := by rfl'
example (x : Int) : result (readJS (js cleanup stop)) x [2,3] = success 7 := by rfl'
example (x : Int) : result (readJS (js cleanup raise)) x [2,3] = failure (x-3) := by rfl'
example (x : Int) : result (readJS (js cleanup first)) x [2,3,1] = none := by rfl'
example (x : Int) : result (readJS (js cleanup sum)) x [2,3,1] = failure (x+2) := by rfl'
example (x : Int) :
    (runFile (readJS (js cleanup first)) (letters "sum") x [2,3]).map (fun t =>
      (t.history.map (fun r => r.entry.request),t.history.map Response.reply,
        match t.phase with | .suspendedYield _ => true | _ => false)) =
      some ([.next .undef,.return .undef],[.ok ⟨.big x,false⟩,.ok ⟨.big (x+1),false⟩],true) := by rfl'

-- A close failure overrides a return or break but preserves a throw.
example (x : Int) : result (readJS (js rejected first)) x [2,2] = failure (x+2) := by rfl'
example (x : Int) : result (readJS (js rejected stop)) x [2,2] = failure (x+2) := by rfl'
example (x : Int) : result (readJS (js rejected raise)) x [2,2] = failure (x-3) := by rfl'
example : ¬ ProgramCorrect (ts rejected first "true") (js rejected first "true") := by
  apply failed_at 0
  rfl'
private def caught := "try { " ++ first ++ " } catch { return x; }"
example (x : Int) : result (readJS (js rejected caught)) x [2,2] = success x := by rfl'
example : check (ts rejected caught same) (js rejected caught same) (-5) = some true := by rfl'

-- A rejection from next is not followed by a return. The method can
-- also reject with undefined when it throws the value sent by next().
example (x : Int) : result (readJS (js "throw await x;")) x [1] = failure x := by rfl'
example (x : Int) : result (readJS (js "throw await x;")) x [1,1] = none := by rfl'
example (x : Int) : result (readJS (js "const sent = yield x; throw sent;")) x [1,0] =
    some (some (.rejected (.thrown .undef))) := by rfl'
example (x : Int) : result (readJS (js "return await x;")) x [2] = success 0 := by rfl'
example (x : Int) : result (readJS (js "return yield await x;")) x [2,1] = success x := by
  rw [show success x = success (0+x) by simp]; rfl'

private def branch := "let total = x; for await (const v of values(x)) {
  if (v < 0n) { continue; } total += v; if (total > 3n) { break; } } return total;"
example : result (readJS (js producer branch)) (-2) [2,1,3,0] = success (-2) := by rfl'
example : result (readJS (js producer branch)) 5 [2,3] = success 10 := by rfl'

example : readTS (ts producer sum post "bigint") = none := by rfl'
example : readPair (ts producer) (js wrong) = none := by rfl'
example : readPair (ts producer) (js producer first) = none := by rfl'
example : readPair (ts producer) (js producer sum "true") = none := by rfl'
example : readPair (ts "yield await x; return x;") (js "yield x; return x;") = none := by rfl'
example : readPair (ts producer) (letters "export " ++ js producer) = none := by rfl'
example : readJS (js "const sent = yield x; yield sent; return x;") = none := by rfl'
example : readJS (js producer "for (const v of values(x)) { return v; } return x;") = none := by rfl'
example : readJS (js producer "for await (const v of values(1n)) { return v; } return x;") =
    none := by rfl'
example : readJS (js producer "for await (const v of other(x)) { return v; } return x;") =
    none := by rfl'
example : readJS (js producer "for await (const x of values(x)) { return x; } return 1n;") =
    none := by rfl'
example : readJS (js producer "for await (const values of values(x)) { return x; } return 1n;") =
    none := by rfl'
example : readJS (js producer "let values = 0n; for await (const v of values(x)) {} return x;") =
    none := by rfl'
example : readJS (js producer "for await (let v of values(x)) {} return v;") = none := by rfl'
example : readJS (js producer "for await (const v of values(x)) {} return v;") = none := by rfl'
example : readJS (js producer "let a = 0n; for await (const v of values(x)) {a + = v;} return a;") =
    none := by rfl'
example : readJS (js producer "for await (const v of values(x)) {v = x;} return x;") = none := by rfl'
example : readJS (js producer "for await (const v of values(x)) {return
    v;} return x;") = none := by rfl'
example : readJS (js producer sum "result === total") = none := by rfl'
example : readJS (js producer ++ letters "sum(1n);") = none := by rfl'

end ECMA.AsyncGenerators.Consumer.Tests
