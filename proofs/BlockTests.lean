import BlockSpec

namespace ECMA.Blocks.Tests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def ts (body : String) (post : String := "r === x") :=
  letters ("export function f(x: bigint): bigint {" ++ body ++
    "} function f_ensures(x: bigint, r: bigint): boolean {return " ++ post ++ ";}")
private def js (body : String) (post : String := "r === x") :=
  letters ("export function f(x) {" ++ body ++
    "} function f_ensures(x,r) {return " ++ post ++ ";}")
private def valid := "try { return 2n / x; } catch { return 0n; } finally { x = 0n; }"
private def formula := "r === (x === 0n ? 0n : 2n / x)"
private def probe (body : String) (x : Int := 1) (post : String := "r === x") :=
  (readPair (ts body post) (js body post)).bind fun f => f.observe [x]

example : readPair (ts valid formula) (js valid formula) |>.isSome := by rfl'
example : check (ts valid formula) (js valid formula) [0] = some true := by rfl'
example : check (ts valid formula) (js valid formula) [-3] = some true := by rfl'
example : check (ts valid formula) (js valid formula) [] = none := by rfl'
example : check (ts valid formula) (js valid formula) [0,1] = none := by rfl'
example : check (ts valid) (js valid) [1] = some false := by rfl'
example : ¬ProgramCorrect (ts valid) (js valid) := failed_at [1] (by rfl')

example : ((readTS (ts valid)).bind (fun f => f.output [1])).map (·.writes) =
    some [(letters "x",0)] := by rfl'
example : ((readTS (ts valid)).bind (fun f => f.output [0])).map (·.writes) =
    some [(letters "x",0)] := by rfl'

example : probe valid 0 "r === 2n / x" =
    some ⟨.returned 0,.failed .rangeError⟩ := by rfl'
example : probe "try { return x; } finally { throw x; }" =
    some ⟨.raised 1,.unexpected⟩ := by rfl'
example : probe "try { throw x; } finally { return x; }" =
    some ⟨.returned 1,.checked true⟩ := by rfl'
example : probe "try { throw 3n; } catch { throw 7n; } finally { x = 9n; }" =
    some ⟨.raised 7,.unexpected⟩ := by rfl'
example : probe "try { return x; } finally { x /= 0n; }" =
    some ⟨.fault .rangeError,.unexpected⟩ := by rfl'
example : probe "try { x *= 2n; x /= 0n; } catch { return x; }" =
    some ⟨.returned 2,.checked false⟩ := by rfl'
example : probe "try { x %= 0n; } catch { x += 1n; } return x;" =
    some ⟨.returned 2,.checked false⟩ := by rfl'
example : probe "try { throw 1n; } catch { x++; } finally { ++x; } return x;" =
    some ⟨.returned 3,.checked false⟩ := by rfl'
example : probe "if (x !== 0n && 2n / x > 0n) { return 1n; } return x;" 0 =
    some ⟨.returned 0,.checked true⟩ := by rfl'
example : probe "try { x += 1n; throw x; } finally { return x; }" =
    some ⟨.returned 2,.checked false⟩ := by rfl'

-- Pair and scope checks apply even to code on paths a sample never executes.
example : readPair (ts valid) (js "try { return 2n / x; } catch { return 0n; }") = none := by rfl'
example : readPair (ts valid) (js valid "true") = none := by rfl'
example : readPair (ts "try { return x; } finally { x++; }")
    (js "try { return x; } finally { x = 0n; }") = none := by rfl'
example : readTS (ts "return\nx;") = none := by rfl'
example : readTS (ts "throw\nx;") = none := by rfl'
example : readTS (ts "throw /*\n*/ x;") = none := by rfl'
example : readTS (ts "try { return x; }") = none := by rfl'
example : readTS (ts "try { return x; } finally { y = 1n; }") = none := by rfl'
example : readTS (ts "if (false) { let y = z; } return x;") = none := by rfl'
example : readTS (ts "{ let y = x; } return y;") = none := by rfl'
example : readTS (ts "const y = x; y += 1n; return y;") = none := by rfl'
example : readTS (ts "x / = 1n; return x;") = none := by rfl'
example : readTS (ts "x + = 1n; return x;") = none := by rfl'
example : readTS (ts "return x;" "r === y") = none := by rfl'

end ECMA.Blocks.Tests
