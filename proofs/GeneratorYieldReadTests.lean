import GeneratorYieldRead

namespace ECMA.Generators.Yields.Tests
open Objects Source
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private def ts (body : String) (post := "value === x") := letters
  ("export function* values(x: bigint): Generator<bigint, bigint, bigint> { " ++ body ++
    " } function values_yields(x: bigint, value: bigint): boolean { return " ++ post ++ "; }")
private def js (body : String) (post := "value === x") := letters
  ("export function* values(x) { " ++ body ++
    " } function values_yields(x, value) { return " ++ post ++ "; }")

private def main := "try { yield x; yield x + 1n; return x - 2n; } finally { yield 2n + x; }"
private def broken := "try { yield x; yield x + 1n; return x - 2n; } finally { yield x * x; }"
private def range := "x <= value && value <= x + 2n"

set_option linter.unusedSimpArgs false in
private theorem valid : ProgramCorrect (ts main range) (js main range) := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters,Numeral.digit,File.judge,File.output,File.args,Item.named,summary,
      Summary.emit,Summary.thenDo,Summary.protect,Generators.Arithmetic.eval,Effect.put,
      AsyncFunctions.Arithmetic.eval,AsyncFunctions.Condition.eval,AsyncFunctions.Comparison.eval]
    grind

example : check (ts main range) (js main range) (-340282366920938463463374607431768211457) =
    some true := program_iff.mp valid _
example : ¬ ProgramCorrect (ts broken range) (js broken range) := by
  apply failed_at (-2)
  rfl'
example : check (ts broken range) (js broken range) 2 = some true := by rfl'
example : check (ts broken range) (js broken range) 340282366920938463463374607431768211457 =
    some false := by rfl'

private def collect (body : String) (x : Int) (qs : List Request) :=
  (runFile (readJS (js body)) (letters "values") x (fun _ => {}) qs).map fun r => r.replies

private def shown (n : Int) : Reply := .ok ⟨.big n,false⟩
private def ended (v : Val) : Reply := .ok ⟨v,true⟩
private def failed (v : Val) : Reply := .error (.thrown v)
private def N := Request.next .undef

example (x : Int) (v : Val) : collect main x [N,.return v,N] =
    some [shown x,shown (2+x),ended v] := by rfl'
example (x : Int) (v : Val) : collect main x [N,.throw v,N] =
    some [shown x,shown (2+x),failed v] := by rfl'
example (x : Int) (v w : Val) : collect main x [N,.throw v,.return w,N] =
    some [shown x,shown (2+x),ended w,ended .undef] := by rfl'
example (x : Int) (v w : Val) : collect main x [N,N,.return v,.throw w] =
    some [shown x,shown (x+1),shown (2+x),failed w] := by rfl'
example (x : Int) : collect main x [N,N,N,N] =
    some [shown x,shown (x+1),shown (2+x),ended (.big (x-2))] := by rfl'
example (v : Val) : collect broken (-2) [N,.return v,N] =
    some [shown (-2),shown 4,ended v] := by rfl'
example (x : Int) (v : Val) : collect main x [.throw v,N] = some [failed v,ended .undef] := by rfl'
example (x : Int) (v : Val) : collect main x [.return v,N] = some [ended v,ended .undef] := by rfl'

private def nested :=
  "try { try { yield x; throw -x; } finally { yield x + 1n; } } finally { yield x + 2n; }"
example (x : Int) (v w : Val) : collect nested x [N,.return v,.throw w,N] =
    some [shown x,shown (x+1),shown (x+2),failed w] := by rfl'
example (x : Int) : collect nested x [N,N,N,N] =
    some [shown x,shown (x+1),shown (x+2),failed (.big (-x))] := by rfl'
example : check (ts nested range) (js nested range) (-9) = some true := by rfl'

private def branches := "yield x; if (x) { yield x + 1n; } else { yield x + 2n; } return x - 3n;"
example : check (ts branches range) (js branches range) 0 = some true := by rfl'
example : check (ts branches range) (js branches range) 10 = some true := by rfl'
example : collect branches 0 [N,N,N] = some [shown 0,shown 2,ended (.big (-3))] := by rfl'
example : collect branches 9 [N,N,N] = some [shown 9,shown 10,ended (.big 6)] := by rfl'

-- Empty canonical histories fail even if the predicate is true.
private def empty := "return x;"
private def partialYield := "if (x) { yield x; } return x;"
example : ¬ ProgramCorrect (ts empty "true") (js empty "true") := by apply failed_at 0; rfl'
example : ¬ ProgramCorrect (ts partialYield) (js partialYield) := by apply failed_at 0; rfl'
example : check (ts partialYield) (js partialYield) (-1) = some true := by rfl'
example : check (ts "throw x;") (js "throw x;") 3 = some false := by rfl'

-- The contract observes neither terminal values nor thrown reasons.
private def received := "const sent = yield x; return sent;"
example (x : Int) (v : Val) : collect received x [N,.next v] = some [shown x,ended v] := by rfl'
example (x : Int) (v : Val) : collect "return yield x;" x [N,.next v] =
    some [shown x,ended v] := by rfl'
example : check (ts received) (js received) 0 = some true := by rfl'
example : check (ts "try { throw x - 2n; } finally { yield x; }")
    (js "try { throw x - 2n; } finally { yield x; }") 4 = some true := by rfl'
example : check (ts "yield x; return -x;") (js "yield x; return -x;") 7 = some true := by rfl'
example : check (ts "yield x; yield x; return x;") (js "yield x; yield x; return x;") 7 =
    some true := by rfl'

example : readPair (ts main range) (js broken range) = none := by rfl'
example : readPair (ts main range) (js main "true") = none := by rfl'
example : readPair (ts main range) (js "try { yield x; yield x + 1n; return x - 2n; } finally {}"
    range) = none := by rfl'
example : readJS (js "const sent = yield x; yield sent; return x;") = none := by rfl'
example : readJS (js "const sent = yield x; if (sent) { yield x; } return x;") = none := by rfl'
example : readJS (js "yield await x; return x;") = none := by rfl'
example : readJS (js "yield* x; return x;") = none := by rfl'
example : readJS (js "yield
    x; return x;") = none := by rfl'
example : readJS (js "yield x; return x;" "value === other") = none := by rfl'
example : readJS (js "yield x; return x;" "value < = x") = none := by rfl'
example : readJS (js "yield x; return x;" "value++ === x") = none := by rfl'
example : readJS (js main range ++ letters "export function f() {}") = none := by rfl'
example : readJS (letters "export function* values(x) { yield x; return x; }") = none := by rfl'
example : readJS (letters "export function* values(x) { yield x; return x; }
function values_ensures(x, y) { return true; }") = none := by rfl'
example : readJS (letters "export function* values(x) { yield x; return x; }
function other_yields(x, y) { return true; }") = none := by rfl'
example : readJS (letters "export function* values(x) { yield x; return x; }
function values_yields(x, x) { return true; }") = none := by rfl'
example : readJS (letters "export async function* values(x) { yield x; return x; }
function values_yields(x, y) { return true; }") = none := by rfl'

end ECMA.Generators.Yields.Tests
