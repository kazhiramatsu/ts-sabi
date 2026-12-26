import AsyncRead

namespace ECMA.AsyncFunctions.ReadTests
open Source Objects
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Snapshots of async/await.ts and the corresponding tsc-rs ESNext output.
private def source := letters "export async function use(x: bigint): Promise<bigint> {
    const y = await x;
    return y + 1n;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
"

private def emitted := letters "export async function use(x) {
    const y = await x;
    return y + 1n;
}
function use_ensures(x, result) {
    return result === x + 1n;
}
"

private theorem positive : ProgramCorrect source emitted := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args,
      Arithmetic.eval, Comparison.eval, Condition.eval, Operand.eval, Code.eval, Effect.put]

example (x : Int) : check source emitted x = some true := program_iff.mp positive x
example : check source emitted (-1234567890123456789012345678901234567890) = some true :=
  program_iff.mp positive _

private def ts (body : String) (post := "result === x + 1n") := letters
  ("export async function use(x: bigint): Promise<bigint> {" ++ body ++
   "} function use_ensures(x: bigint, result: bigint): boolean { return " ++ post ++ "; }")

private def js (body : String) (post := "result === x + 1n") := letters
  ("export async function use(x) {" ++ body ++
   "} function use_ensures(x, result) { return " ++ post ++ "; }")

private def broken := "const y = await x; return y - 1n;"
example : ¬ ProgramCorrect (ts broken) (js broken) := by
  apply failed_at 0
  rfl'

private def partialThrow := "if (x < 0n) { throw await x; } return await x + 1n;"
example : check (ts partialThrow) (js partialThrow) 3 = some true := by rfl'
example : ¬ ProgramCorrect (ts partialThrow) (js partialThrow) := by
  apply failed_at (-18446744073709551617)
  rfl'
example : (runFile (readJS (js partialThrow)) (letters "use") (-3) {} 1).map
    (fun (p, t) => t.world.promises p) = some (some (.rejected (.thrown (.big (-3))))) := by rfl'

private def protectedBody :=
  "try {
     const y = await x;
     if (y < 0n) { throw y; }
     return await y + 1n;
   } catch {
     return await (1n - x);
   } finally {
     await 0n;
   }"
private def protectedPost := "x < 0n ? result === 1n - x : result === x + 1n"

example : ProgramCorrect (ts protectedBody protectedPost) (js protectedBody protectedPost) := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args,
      Arithmetic.eval, Comparison.eval, Condition.eval, Operand.eval, Code.eval,
      Exit.thenDo, Exit.recover, Effect.put]
    grind

private def overrides := "try { throw await x; } finally { return await (x + 1n); }"
example : ProgramCorrect (ts overrides) (js overrides) := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args,
      Arithmetic.eval, Comparison.eval, Condition.eval, Operand.eval, Code.eval,
      Exit.thenDo, Effect.put]

private def arithmetic := "const a = await (x * x); return a - -1n;"
private def arithmeticPost := "result > 0n && result !== x * x && result === x * x + 1n"
example : check (ts arithmetic arithmeticPost) (js arithmetic arithmeticPost)
    340282366920938463463374607431768211457 = some true := by rfl'

-- The argument, operator precedence, and await itself remain observable.
example : (runFile (readJS (js "return await x + 1n;")) (letters "use") 5 {} 0).map
    (fun (_, t) => t.world.jobs) = some [.reaction (.resume 0) (.ok (.big 5))] := by rfl'
example : (runFile (readJS (js "return await (x + 1n);")) (letters "use") 5 {} 0).map
    (fun (_, t) => t.world.jobs) = some [.reaction (.resume 0) (.ok (.big 6))] := by rfl'
example : runFile (readJS emitted) (letters "use_ensures") 5 {} 0 = none := by rfl'
example : readPair source (js "const y = x; return y + 1n;") = none := by rfl'
example : readPair source (js "const y = await x; return y + 1n;" "true") = none := by rfl'
example : readPair source (js broken) = none := by rfl'
example : readPair source (emitted ++ letters "function extra() {}") = none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS source = none := by rfl'
example : readJS (letters "export async function use(x) { return await x; }") = none := by rfl'
example : readTS (ts "const a: boolean = await x; return a;") = none := by rfl'
example : readJS (js "const a: bigint = await x; return a;") = none := by rfl'
example : readJS (js "const a = await b; const b = x; return a;") = none := by rfl'
example : readJS (js "const x = await x; return x;") = none := by rfl'
example : readJS (js "const a = x; if (x > 0n) { const a = x; } return a;") = none := by rfl'
example : readJS (js "try { throw x; } catch (e) {} return e;") = none := by rfl'
example : readJS (js "return\nx;") = none := by rfl'
example : readJS (js "throw\nx;") = none := by rfl'
example : readJS (js "return 01n;") = none := by rfl'
example : readJS (js "return x--1n;") = none := by rfl'
example : readJS (js "return x + 1;") = none := by rfl'
example : readJS (js "return await missing(x);") = none := by rfl'
example : readJS (js "return x;" "result == x") = none := by rfl'
example : readJS (js "return x;" "result < = x") = none := by rfl'
example : readJS (js "return x;" "result === global") = none := by rfl'
example : readJS (js "return x;" "result = x") = none := by rfl'
example : readJS (js "return x;" "result === x; sideEffect()") = none := by rfl'
example : readJS (js "return x;" "result === await x") = none := by rfl'

end ECMA.AsyncFunctions.ReadTests
