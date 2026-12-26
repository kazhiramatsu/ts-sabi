import ForOfRead

namespace ECMA.ForOf.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

local macro "proveArrayLoop" : tactic =>
  `(tactic| (
      apply ECMA.ForOf.verify
      · rfl'
      · rfl'
      · intro a x
        simp [Source.letters, Numeral.digit, ECMA.ForOf.Reader.lower, ECMA.ForOf.Reader.write, Body.safe, Body.frame, Body.resume, Good,
          result, Reducer.step, Expression.eval, ECMA.Loops.Block.requires, ECMA.Loops.Update.apply,
          ECMA.Loops.Layout.env, ECMA.Loops.route, ECMA.Loops.catches, ECMA.Loops.Completion.catchBreak,
          ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Comparison.eval,
          ECMA.AsyncFunctions.Condition.eval, ECMA.Effect.put] <;> grind))

-- Snapshots of the TypeScript fixtures and their tsc-rs ESNext output.
private def forOfTS := letters "export function positives(xs: readonly bigint[]): bigint {
    let total = 0n;
    items: for (const value of xs) {
        if (value < 0n) continue items;
        total += value;
    }
    return total;
}

function positives_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, v) => v >= 0n ? a + v : a, 0n);
}
"
private def forOfJS := letters "export function positives(xs) {
    let total = 0n;
    items: for (const value of xs) {
        if (value < 0n)
            continue items;
        total += value;
    }
    return total;
}
function positives_ensures(xs, result) {
    return result === xs.reduce((a, v) => v >= 0n ? a + v : a, 0n);
}
"

set_option linter.unusedSimpArgs false in
private theorem forOfVerified : ProgramCorrect forOfTS forOfJS := by
  proveArrayLoop

private def forOfProductTS := letters "export function product(values: readonly bigint[]): bigint {
    let acc: bigint = 1n;
    scan: for (const v of values) {
        if (v === 0n) {
            acc = 0n;
            break scan;
        }
        if (v === 1n) continue;
        acc *= v;
    }
    return acc;
}

function product_ensures(values: readonly bigint[], result: bigint): boolean {
    return result === values.reduce((a, x) => a * x, 1n);
}
"
private def forOfProductJS := letters "export function product(values) {
    let acc = 1n;
    scan: for (const v of values) {
        if (v === 0n) {
            acc = 0n;
            break scan;
        }
        if (v === 1n)
            continue;
        acc *= v;
    }
    return acc;
}
function product_ensures(values, result) {
    return result === values.reduce((a, x) => a * x, 1n);
}
"

set_option linter.unusedSimpArgs false in
private theorem forOfProductVerified : ProgramCorrect forOfProductTS forOfProductJS := by
  proveArrayLoop

private def forOfFaultTS := letters "export function truncated(xs: readonly bigint[]): bigint {
    let total = 0n;
    for (const x of xs) {
        if (x === 0n) break;
        total += x;
    }
    return total;
}

function truncated_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((sum, x) => sum + x, 0n);
}
"
private def forOfFaultJS := letters "export function truncated(xs) {
    let total = 0n;
    for (const x of xs) {
        if (x === 0n)
            break;
        total += x;
    }
    return total;
}
function truncated_ensures(xs, result) {
    return result === xs.reduce((sum, x) => sum + x, 0n);
}
"

example : check forOfFaultTS forOfFaultJS [0,1] = some false := by rfl'
example : ¬ ProgramCorrect forOfFaultTS forOfFaultJS := by
  apply failed_at [0, 1]
  rfl'

-- The native length bound is inclusive at 2^32-1. Instantiate the
-- theorem symbolically, without allocating this many elements.
example (x : Int) :
    check forOfTS forOfJS (List.replicate 4294967295 x) = some true := by
  apply program_iff.mp forOfVerified
  rw [valid_iff, List.length_replicate]
  decide

example (xs : List Int) (ok : xs.length < NativeArray.limit) :
    check forOfProductTS forOfProductJS xs = some true :=
  program_iff.mp forOfProductVerified xs ((valid_iff xs).mpr ok)

private theorem productRead : (readPair forOfProductTS forOfProductJS).isSome = true := by rfl'
private def product := (readPair forOfProductTS forOfProductJS).get productRead
private theorem productPair : Corresponds forOfProductTS forOfProductJS product :=
  readPair_iff.mp (Option.some_get productRead).symm

example : product.output [] = some 1 := by rfl'
example : (product.observe []).pulls = 1 := by rfl'
example : (product.observe [1, -3, 4]).used = 3 := by rfl'
example : (product.observe [1, -3, 4]).pulls = 4 := by rfl'
example : product.output [1, -3, 4] = some (-12) := by rfl'
example (tail : List Int) : (product.observe (2 :: 0 :: tail)).used = 2 := by rfl'
example (tail : List Int) : (product.observe (2 :: 0 :: tail)).closed = true := by rfl'
example (tail : List Int) : (product.observe (2 :: 0 :: tail)).pulls = 2 := by rfl'
example (tail : List Int) : product.output (2 :: 0 :: tail) = some 0 := by rfl'

example (xs : List Int) (obs : Observation) :
    ¬ Invoked (readJS forOfProductJS) (letters "product_ensures") xs obs := by
  rintro ⟨_, read, eq, _⟩
  obtain rfl := Option.some.inj (read.symm.trans productPair.2)
  have name : product.name = letters "product" := by rfl'
  rw [name] at eq
  exact (by decide : letters "product_ensures" ≠ letters "product") eq

private def ts (body : String) (rhs := "a + x") (seed := "0n") := letters
  ("export function f(xs: readonly bigint[]): bigint { let y=" ++ seed ++
   "; for (const v of xs) {" ++ body ++ "} return y; }" ++
   "function f_ensures(xs: readonly bigint[],r: bigint): boolean { return r === xs.reduce((a,x)=>"
    ++ rhs ++ ", " ++ seed ++ "); }")

private def js (body : String) (rhs := "a + x") (seed := "0n") := letters
  ("export function f(xs) { let y=" ++ seed ++ "; for (const v of xs) {" ++ body ++
   "} return y; } function f_ensures(xs,r) { return r === xs.reduce((a,x)=>"
    ++ rhs ++ ", " ++ seed ++ "); }")

private def returnZero := "if (v===0n) return 0n; y *= v;"
set_option linter.unusedSimpArgs false in
example : ProgramCorrect (ts returnZero "a*x" "1n") (js returnZero "a*x" "1n") := by
  proveArrayLoop

private def absolute := "y += v < 0n ? -v : v;"
private def absoluteSpec := "x < 0n ? a - x : a + x"
set_option linter.unusedSimpArgs false in
example : ProgramCorrect (ts absolute absoluteSpec) (js absolute absoluteSpec) := by
  proveArrayLoop

private def count := "if (v===0n) {continue;} y++;"
private def countSpec := "x===0n ? a : a + 1n"
set_option linter.unusedSimpArgs false in
example : ProgramCorrect (ts count countSpec) (js count countSpec) := by
  proveArrayLoop

private def ordered := "y=y*10n+v;"
example : (readJS (js ordered)).bind (fun f => f.output [4,5,6]) = some 456 := by rfl'
example : (readJS (js ordered)).bind (fun f => f.output [6,5,4]) = some 654 := by rfl'
example : (readJS (js "y -= v; y--;")).bind
    (fun f => f.output [1,2,3]) = some (-9) := by rfl'
example : check (ts "if (v < 0n) throw v; y+=v;") (js "if (v < 0n) throw v; y+=v;")
    [1, -1, 2] = some false := by rfl'

-- Different bodies, defaults, postconditions and parameter annotations.
example : readPair (ts "y+=v;") (js "y-=v;") = none := by rfl'
example : readPair (ts "y+=v;") (js "y+=v;" "a-x") = none := by rfl'
example : readPair (ts "y+=v;") (js "y+=v;" "a+x" "1n") = none := by rfl'
example : readJS forOfTS = none := by rfl'
example : readTS forOfJS = none := by rfl'
example : readTS (letters "export function f(xs: bigint[]): bigint {
    let y=0n; for(const v of xs){ y+=v; } return y;
  } function f_ensures(xs: readonly bigint[],r: bigint): boolean {
    return r === xs.reduce((a,x)=>a+x,0n);
  }") = none := by rfl'

-- Custom iterators, writes to the array or item, and reductions without
-- an initial value do not imply the assumptions of the array theorem.
private def altered (head : String) (spec := "xs.reduce((a,x)=>a+x,0n)") := letters
  ("export function f(xs){let y=0n;" ++ head ++
    "{y+=v;} return y;} function f_ensures(xs,r){return r===" ++ spec ++ ";}")

example : readJS (altered "for(const v of xs.values())") = none := by rfl'
example : readJS (altered "for(const v of other)") = none := by rfl'
example : readJS (altered "for(const v in xs)") = none := by rfl'
example : readJS (altered "for await(const v of xs)") = none := by rfl'
example : readJS (altered "for(const v of xs)" "xs.reduce((a,x)=>a+x)") = none := by rfl'
example : readJS (altered "for(const v of xs)" "xs.reduceRight((a,x)=>a+x,0n)") = none := by rfl'
example : readJS (altered "for(const v of xs)" "xs.reduce((a,a)=>a,0n)") = none := by rfl'
example : readJS (altered "for(const v of xs)" "xs.reduce((a,x)=>a+y,0n)") = none := by rfl'
example : readJS (js "v+=y;") = none := by rfl'
example : readJS (js "xs[0]=y;") = none := by rfl'
example : readJS (js "y+=xs[0];") = none := by rfl'
example : readJS (js "y+=missing;") = none := by rfl'
example : readJS (js "y+=1;") = none := by rfl'
example : readJS (js "y+=01n;") = none := by rfl'
example : readJS (js "y + = v;") = none := by rfl'
example : readJS (js "y\n++;") = none := by rfl'
example : readJS (js "return\r\nv;") = none := by rfl'
example : readJS (js "throw\rv;") = none := by rfl'
example : readJS (js "break unknown;") = none := by rfl'
example : readJS (js "continue missing;") = none := by rfl'

end ECMA.ForOf.ReadTests
