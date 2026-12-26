import LoopRead
namespace ECMA.Loops.ReadTests
open Source
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

-- The same obligations are generated for each control-flow form.
local macro "proveLoop" : tactic =>
  `(tactic| (
      apply ECMA.Loops.verify
      · rfl'
      all_goals
        intros
        simp [Source.letters, Numeral.digit, File.initial, File.advance,
          File.keep, File.holds, File.valid, File.args, Loop.entryVC, Loop.stepVC, Loop.roundVC,
          Loop.setup, Loop.rank, Loop.update, Loop.resultOf, Block.requires, Update.apply,
          Layout.env, Layout.handler, Cases.selection, Cases.select, Cases.fallback, Cases.requires,
          route, catches, Completion.catchBreak, Completion.cleanup,
          Next.good, Decreases, distance, ECMA.AsyncFunctions.Arithmetic.eval,
          ECMA.AsyncFunctions.Comparison.eval, ECMA.AsyncFunctions.Condition.eval, ECMA.Effect.put] <;> grind))

-- The control fixtures and their tsc-rs ESNext emissions.
private def doWhileTS := letters "export function atLeastOne(x: bigint): bigint {
    let i = x;
    do {
        ++i;
    } while (i < 1n);
    return i;
}

function atLeastOne_ensures(x: bigint, result: bigint): boolean {
    return x < 0n ? result === 1n : result === x + 1n;
}

function atLeastOne_invariant(x: bigint, i: bigint): boolean {
    return x < 0n ? i <= 1n : i === x + 1n;
}
"
private def doWhileJS := letters "export function atLeastOne(x) {
    let i = x;
    do {
        ++i;
    } while (i < 1n);
    return i;
}
function atLeastOne_ensures(x, result) {
    return x < 0n ? result === 1n : result === x + 1n;
}
function atLeastOne_invariant(x, i) {
    return x < 0n ? i <= 1n : i === x + 1n;
}
"

set_option linter.unusedSimpArgs false in
private theorem doWhileVerified : ProgramCorrect doWhileTS doWhileJS := by
  proveLoop

private def whileTS := letters "export function scale(x: bigint): bigint {
    let i: bigint = x;
    let total = 0n;
    while (i > 0n) {
        i--;
        total += 3n;
    }
    return total;
}

function scale_ensures(x: bigint, result: bigint): boolean {
    return x > 0n ? result === 3n * x : result === 0n;
}

function scale_invariant(x: bigint, i: bigint, total: bigint): boolean {
    return x > 0n ? i >= 0n && total === 3n * (x - i) : i === x && total === 0n;
}
"
private def whileJS := letters "export function scale(x) {
    let i = x;
    let total = 0n;
    while (i > 0n) {
        i--;
        total += 3n;
    }
    return total;
}
function scale_ensures(x, result) {
    return x > 0n ? result === 3n * x : result === 0n;
}
function scale_invariant(x, i, total) {
    return x > 0n ? i >= 0n && total === 3n * (x - i) : i === x && total === 0n;
}
"

set_option linter.unusedSimpArgs false in
private theorem whileVerified : ProgramCorrect whileTS whileJS := by
  proveLoop

private def forTS := letters "export function bounded(x: bigint): bigint {
    let total = 0n;
    outer: for (let i = 0n; i < x; ++i) {
        if (i === 5n) break outer;
        if (i === 0n) continue outer;
        total += 2n;
    }
    return total;
}

function bounded_ensures(x: bigint, result: bigint): boolean {
    return x <= 1n ? result === 0n : (x >= 5n ? result === 8n : result === 2n * (x - 1n));
}

function bounded_invariant(x: bigint, total: bigint, i: bigint): boolean {
    return i >= 0n && i <= 5n && (i === 0n || i <= x) && (i === 0n ? total === 0n : total === 2n * (i - 1n));
}
"
private def forJS := letters "export function bounded(x) {
    let total = 0n;
    outer: for (let i = 0n; i < x; ++i) {
        if (i === 5n)
            break outer;
        if (i === 0n)
            continue outer;
        total += 2n;
    }
    return total;
}
function bounded_ensures(x, result) {
    return x <= 1n ? result === 0n : (x >= 5n ? result === 8n : result === 2n * (x - 1n));
}
function bounded_invariant(x, total, i) {
    return i >= 0n && i <= 5n && (i === 0n || i <= x) && (i === 0n ? total === 0n : total === 2n * (i - 1n));
}
"

set_option linter.unusedSimpArgs false in
private theorem forVerified : ProgramCorrect forTS forJS := by
  proveLoop

-- No simulation bound is required for the true programs.
example (x : Int) : ∃ n, checkWithin whileTS whileJS x n = some true :=
  program_iff.mp whileVerified x
example : ∃ n, checkWithin doWhileTS doWhileJS (-(2^256)) n = some true :=
  program_iff.mp doWhileVerified _
example : ∃ n, checkWithin forTS forJS (2^256) n = some true :=
  program_iff.mp forVerified _

private def faultTS := letters "export function misplaced(x: bigint): bigint {
    let i = 0n;
    while (i < x) {
        if (i === 2n) break;
        i += 1n;
    }
    return i;
}

function misplaced_ensures(x: bigint, result: bigint): boolean {
    return x <= 0n ? result === 0n : result === x;
}
"
private def faultJS := letters "export function misplaced(x) {
    let i = 0n;
    while (i < x) {
        if (i === 2n)
            break;
        i += 1n;
    }
    return i;
}
function misplaced_ensures(x, result) {
    return x <= 0n ? result === 0n : result === x;
}
"

private theorem accepted : (readPair faultTS faultJS).isSome = true := by rfl'
private def faulty := (readPair faultTS faultJS).get accepted
example : faulty.output 3 = some 2 := by rfl'
example : faulty.judge 3 = some false := by rfl'
example : check faultTS faultJS 2 = some true := by rfl'
example : ¬ ProgramCorrect faultTS faultJS := by
  apply failed_at 3
  rfl'

private def ts (body : String) (post := "r >= 0n") := letters
  ("export function f(x: bigint): bigint {" ++ body ++
    "} function f_ensures(x: bigint, r: bigint): boolean { return " ++ post ++ "; }")
private def js (body : String) (post := "r >= 0n") := letters
  ("export function f(x) {" ++ body ++
    "} function f_ensures(x, r) { return " ++ post ++ "; }")

private def simple := "let i = x; while (i < 0n) { ++i; } return i;"
-- An invariant can be omitted if the negated guard suffices on exit.
set_option linter.unusedSimpArgs false in
private theorem simpleVerified : ProgramCorrect (ts simple) (js simple) := by
  proveLoop

example : checkWithin (ts simple) (js simple) (-3) 3 = none := by rfl'
example : checkWithin (ts simple) (js simple) (-3) 4 = some true := by rfl'

-- An abrupt cleanup replaces the old completion, including a throw.
private def cleanup :=
  "let i = x; while (true) { try { throw i; } finally { return x + 1n; } } return x;"
set_option linter.unusedSimpArgs false in
example : ProgramCorrect (ts cleanup "r === x + 1n") (js cleanup "r === x + 1n") := by
  proveLoop

private def observed (body : String) (x : Int) (n := 16) :=
  (readJS (js body)).bind fun f => f.simulate x n

-- A caught continue still invokes the for-update, while a break bypasses it.
example : observed "let i=0n; outer: for (; i<x; i++) {
    if (i===3n) break outer; continue outer;
  } return i;" 5 = some 3 := by rfl'
example : observed "let i=x; do { i--; } while (i>4n); return i;" 0 = some (-1) := by rfl'
example : observed "let i=x; iffy: while (i>0n) {
    try { continue iffy; } finally { --i; }
  } return i;" 5 = some 0 := by rfl'
example : observed "let i=x; do {
    try { return i; } finally { i *= 3n; }
  } while (true); return i;" 5 = some 5 := by rfl'
example : observed "let i=x; while (true) {
    try { return i; } finally { i *= 3n; break; }
  } return i;" 5 = some 15 := by rfl'
example : observed "let i=x; while (i>0n) {
    if (i>4n) { i = i - 4n; } else { i -= 1n; }
  } return i;" 6 = some 0 := by rfl'

-- Failure to terminate is not a postcondition counterexample. Prove an
-- actual self-loop without relying on a particular observation limit.
private def spin := "let i = 0n; while (i < x) { continue; } return i;"
private theorem parses : (readPair (ts spin) (js spin)).isSome = true := by rfl'
private def spinning := (readPair (ts spin) (js spin)).get parses

private theorem fixed {σ : Type} {step : σ → Next σ} {s : σ} (same : step s = .more s)
    (n : Nat) : runFor step n (.more s) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runFor, same, ih]

example : ¬ ProgramCorrect (ts spin) (js spin) := by
  intro valid
  have pair : Corresponds (ts spin) (js spin) spinning :=
    readPair_iff.mp (Option.some_get parses).symm
  obtain ⟨_, ran, _⟩ := pair.correct.mp valid 1
  have initial : spinning.loop.enter 1 = .more ⟨1,0,0⟩ := by rfl'
  have same : spinning.loop.step ⟨1,0,0⟩ = .more ⟨1,0,0⟩ := by rfl'
  rw [initial] at ran
  obtain ⟨n, observed⟩ := ran.finite
  rw [fixed same n] at observed
  contradiction

-- Structural correspondence includes all annotations and the exact test.
example : readTS faultJS = none := by rfl'
example : readJS faultTS = none := by rfl'
example : readPair (ts simple) (js simple "true") = none := by rfl'
example : readPair (ts simple) (js "let i=x; while (i<=0n) { ++i; } return i;") =
    none := by rfl'
example : readPair (ts simple) (js simple ++ letters " function f_invariant(x,i){return true;}") =
    none := by rfl'
example : readJS (js simple ++ letters " function f_invariant(i,x){return true;}") = none := by rfl'
example : readJS (js simple ++ letters " function f_invariant(x,i){return y===i;}") = none := by rfl'
example : readJS (js simple "r===i") = none := by rfl'
example : readJS (js "let x=0n; while(x<1n){x++;} return x;") = none := by rfl'
example : readJS (js "let i=j; let j=x; while(i>0n){i--;} return i;") = none := by rfl'
example : readJS (js "let i=i; while(i>0n){i--;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){--x;} return i;") = none := by rfl'
example : readJS (js "for(let i=0n;i<x;i++){continue;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){break other;} return i;") = none := by rfl'
example : readJS (js "let i=x; a: while(i>0n){continue b;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){i + = 1n;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){i * = 1n;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){i - -;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){i=1;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){i=01n;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){i\n--;} return i;") = none := by rfl'
example : readJS (js "let i=x; a: while(i>0n){break\na;} return i;") = none := by rfl'
example : readJS (js "let i=x; a: while(i>0n){continue\r\na;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){throw\ri;} return i;") = none := by rfl'
example : readJS (js "let i=x; while(i>0n){i--;} return\ni;") = none := by rfl'

private def switchTS := letters "export function dispatch(x: bigint): bigint {
    let y = 0n;
    switch (x) {
        case 0n:
            y = 2n;
        default:
            y += 3n;
        case 1n:
            y += 5n;
            break;
        case 2n:
            y = 7n;
    }
    return y;
}

function dispatch_ensures(x: bigint, result: bigint): boolean {
    return x === 0n ? result === 10n : (x === 1n ? result === 5n : (x === 2n ? result === 7n : result === 8n));
}
"
private def switchJS := letters "export function dispatch(x) {
    let y = 0n;
    switch (x) {
        case 0n:
            y = 2n;
        default:
            y += 3n;
        case 1n:
            y += 5n;
            break;
        case 2n:
            y = 7n;
    }
    return y;
}
function dispatch_ensures(x, result) {
    return x === 0n ? result === 10n : (x === 1n ? result === 5n : (x === 2n ? result === 7n : result === 8n));
}
"

set_option linter.unusedSimpArgs false in
private theorem switchVerified : ProgramCorrect switchTS switchJS := by
  proveLoop

private def catchFinallyTS := letters "export function recover(x: bigint): bigint {
    let total = x;
    try {
        if (x < 0n) throw x;
        return total;
    } catch (error) {
        if (error === x) total = -total;
        else throw error;
    } finally {
        total++;
        if (x === 0n) return total;
    }
    return total;
}

function recover_ensures(x: bigint, result: bigint): boolean {
    return x > 0n ? result === x : result === 1n - x;
}
"
private def catchFinallyJS := letters "export function recover(x) {
    let total = x;
    try {
        if (x < 0n)
            throw x;
        return total;
    }
    catch (error) {
        if (error === x)
            total = -total;
        else
            throw error;
    }
    finally {
        total++;
        if (x === 0n)
            return total;
    }
    return total;
}
function recover_ensures(x, result) {
    return x > 0n ? result === x : result === 1n - x;
}
"

set_option linter.unusedSimpArgs false in
private theorem catchFinallyVerified : ProgramCorrect catchFinallyTS catchFinallyJS := by
  proveLoop

private def switchLoopTS := letters "export function stopAtThree(x: bigint): bigint {
    let i = 0n;
    outer: for (; i < x; i++) {
        switch (i) {
            case 0n:
                continue outer;
            default:
                break;
            case 3n:
                break outer;
        }
        i++;
    }
    return i;
}

function stopAtThree_ensures(x: bigint, result: bigint): boolean {
    return x <= 0n ? result === 0n : (x === 1n ? result === 1n : result === 3n);
}

function stopAtThree_invariant(x: bigint, i: bigint): boolean {
    return i === 0n || (i === 1n && x >= 1n) || (i === 3n && x >= 2n);
}
"
private def switchLoopJS := letters "export function stopAtThree(x) {
    let i = 0n;
    outer: for (; i < x; i++) {
        switch (i) {
            case 0n:
                continue outer;
            default:
                break;
            case 3n:
                break outer;
        }
        i++;
    }
    return i;
}
function stopAtThree_ensures(x, result) {
    return x <= 0n ? result === 0n : (x === 1n ? result === 1n : result === 3n);
}
function stopAtThree_invariant(x, i) {
    return i === 0n || (i === 1n && x >= 1n) || (i === 3n && x >= 2n);
}
"

set_option linter.unusedSimpArgs false in
private theorem switchLoopVerified : ProgramCorrect switchLoopTS switchLoopJS := by
  proveLoop

-- Matching is decided before executing any case body. The first
-- matching repeated key wins, even when subsequent code changes it.
example : observed "let i=x; switch(i) {
    case 1n: i=2n;
    case 8n: i+=4n; break;
    case 1n: i=0n;
  } return i;" 1 = some 6 := by rfl'
example : observed "let i=x; switch(i) {
    default: i+=1n;
    case 2n: i*=2n; break;
  } return i;" 2 = some 4 := by rfl'
example : observed "let i=x; switch(i) {
    default: i+=1n;
    case 2n: i*=2n; break;
  } return i;" 3 = some 8 := by rfl'
example : observed "let i=x; switch(i) {
    case 0n: break;
    case 1n: switch (i) { default: i+=2n; break; } i*=3n; break;
    default: i--;
  } return i;" 1 = some 9 := by rfl'
example : observed "switch(x) { case 1n: return 2n; } return x;" 4 = some 4 := by rfl'

-- Lexical catch parameters remain visible in nested handlers, and a
-- finally block can change the saved exit and the store independently.
example : observed "try { throw 2n; } catch (a) {
    try { throw x; } catch (b) { return a + b; }
  }" 11 = some 13 := by rfl'
example : observed "let i=0n; try { throw x; }
  catch { i+=2n; } finally { i*=3n; } return i;" 9 = some 6 := by rfl'
example : observed "let i=x; while(i>0n) {
    try { throw i; } catch (error) { continue; } finally { --i; }
  } return i;" 5 = some 0 := by rfl'

private def unhandled :=
  "try { throw x; } catch (error) { throw error + 1n; } finally { throw -x; }"
example : raised (ts unhandled) (js unhandled) 7 = some (-7) := by rfl'
example : ¬ ProgramCorrect (ts unhandled) (js unhandled) := by
  apply raised_at 7 (-7)
  rfl'

example : readJS (js "break; return x;") = none := by rfl'
example : readJS (js "continue; return x;") = none := by rfl'
example : readJS (js "switch(x) { case 0n: continue; } return x;") = none := by rfl'
example : readJS (js "switch(x) { case 0n: break outer; } return x;") = none := by rfl'
example : readJS (js "switch(x) { default: break; default: break; } return x;") = none := by rfl'
example : readJS (js "switch(x) { return 0n; case 1n: return x; }") = none := by rfl'
example : readJS (js "switch(x) { case 0n return 1n; } return x;") = none := by rfl'
example : readJS (js "switch(x) { case missing: return 0n; } return x;") = none := by rfl'
example : readJS (js "try { return x; }") = none := by rfl'
example : readJS (js "try { throw x; } catch (x) { return x; }") = none := by rfl'
example : readJS (js "try { throw x; } catch (a) { a++; return a; }") = none := by rfl'
example : readJS (js "try { throw x; } catch (a) {} return a;") = none := by rfl'
example : readJS (js "try { throw x; } catch (a) {} finally { return a; }") = none := by rfl'
example : readJS (js "try { throw x; } catch () { return x; }") = none := by rfl'
example : readJS (js "try { throw x; } finally {} catch { return x; }") = none := by rfl'
example : readJS (js "try { throw x; } catch { return x; } catch { return 0n; }") = none := by rfl'
example : readJS (js "try { throw x; } catch { return x; }" ++
    letters " function f_invariant(x){return true;}") = none := by rfl'

-- The finally clause masks the first exception for input -1.
private def throwTS := letters "export function checked(x: bigint): bigint {
    try {
        if (x < 0n) throw x;
        return x;
    } finally {
        if (x === -1n) throw 7n;
    }
}

function checked_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def throwJS := letters "export function checked(x) {
    try {
        if (x < 0n)
            throw x;
        return x;
    }
    finally {
        if (x === -1n)
            throw 7n;
    }
}
function checked_ensures(x, result) {
    return result === x;
}
"
example : raised throwTS throwJS (-1) = some 7 := by rfl'
example : ¬ ProgramCorrect throwTS throwJS := by
  apply raised_at (-1) 7
  rfl'

end ECMA.Loops.ReadTests
