import AsyncArrayFoldExact

namespace ECMA.AsyncArrayFold.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def goodTS := letters "export async function arrayFold(xs: readonly bigint[], scale: bigint): Promise<bigint> {
    let total: bigint = scale;
    for await (const x of xs) {
        total = total + x * scale;
    }
    return total;
}

function arrayFold_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((a, v) => factor * v + a, factor);
}
"
private def goodJS := letters "export async function arrayFold(xs, scale) {
    let total = scale;
    for await (const x of xs) {
        total = total + x * scale;
    }
    return total;
}
function arrayFold_ensures(xs, factor, result) {
    return result === xs.reduce((a, v) => factor * v + a, factor);
}
"
private def brokenTS := letters "export async function arrayFoldBroken(xs: readonly bigint[]): Promise<bigint> {
    let sum = 0n;
    for await (const item of xs) {
        sum = 2n * sum + item;
    }
    return sum;
}

function arrayFoldBroken_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => a + x, 0n);
}
"
private def brokenJS := letters "export async function arrayFoldBroken(xs) {
    let sum = 0n;
    for await (const item of xs) {
        sum = 2n * sum + item;
    }
    return sum;
}
function arrayFoldBroken_ensures(xs, result) {
    return result === xs.reduce((a, x) => a + x, 0n);
}
"

example : ProgramCorrect goodTS goodJS := by
  apply proved_all <;> rfl'

-- The proof includes the operational value, the independently evaluated
-- expected value, and the absence of any shorter counterexample.
private theorem smallest :
    ∃ f, readPair brokenTS brokenJS = some f ∧ ShortestFailure brokenTS brokenJS f [1,1] 0 ∧
      f.returned [1,1] 0 = 3 ∧ f.wanted [1,1] 0 = 2 := by
  refine ⟨(readPair brokenTS brokenJS).get (by decide +kernel),by rfl',?_,?_,?_⟩
  · apply exact_failure <;> rfl'
  · rfl'
  · rfl'

example : ¬ ProgramCorrect brokenTS brokenJS := by
  obtain ⟨_,_,bad,_⟩ := smallest
  exact bad.refutes

example : ∃ f, Corresponds brokenTS brokenJS f ∧ Execution [1,1] (f.step 0) (f.initial 0) 3 := by
  obtain ⟨f,parsed,bad,value,_⟩ := smallest
  rw [← value]
  exact ⟨f,readPair_iff.mp parsed,bad.asyncExec⟩

example (x : Int) : check brokenTS brokenJS [x] 0 = some true := by
  obtain ⟨_,_,bad,_⟩ := smallest
  exact bad.shorter [x] (by simp) 0

private def source := letters "export async function f(xs:readonly bigint[]):Promise<bigint>{
let a=0n;for await(const x of xs){a=a+x;}return a;}
function f_ensures(xs:readonly bigint[],out:bigint):boolean{return out===xs.reduce((s,y)=>s+y,0n);}"

private def target (body := "let a=0n;for await(const x of xs){a=a+x;}return a;")
    (post := "return out===xs.reduce((s,y)=>s+y,0n);") (intro := "async function") :=
  letters ("export " ++ intro ++ " f(xs){" ++ body ++ "}function f_ensures(xs,out){" ++ post ++ "}")

example : ProgramCorrect source (target) := by
  apply verify <;> first | rfl' | intros; rfl'

example : readPair source (target "let a=0n;for await(const x of xs){a=a-x;}return a;") = none :=
  by decide +kernel
example : readPair source (target (post := "return out===xs.reduce((s,y)=>s-y,0n);")) = none :=
  by decide +kernel

private def fold? (text : String) : Option Arrays.Methods.Fold := do
  let tokens ← Arrays.Methods.Reader.items (letters text)
  Reader.reducer false 200 (letters "xs") none tokens

example : fold? "let a=0n;for(const x of xs){a=a+x;}return a;" = none := by decide +kernel
example : fold? "let a=0n;for await(const xs of xs){a=a+xs;}return a;" = none := by decide +kernel
example : fold? "let a=0n;for await(const x of xs){a=missing+x;}return a;" = none := by decide +kernel
example : fold? "let a=0n;for await(const x of xs){a=a+x;break;}return a;" = none := by decide +kernel
#guard fold? "let a=0n;for await(const a of xs){a=a+a;}return a;" = none
#guard fold? "let a=0n;for await(const x in xs){a=a+x;}return a;" = none
#guard fold? "let a=0n;for await(const x of ys){a=a+x;}return a;" = none
#guard fold? "let a=0n;for await(const x of xs){a=x;}return x;" = none
#guard fold? "let a=0n;for await(const x of xs){x=a+x;}return a;" = none
#guard fold? "let a=0n;for await(const x of xs){a=await x;}return a;" = none
#guard fold? "let a=x;for await(const x of xs){a=a+x;}return a;" = none
#guard fold? "const a=0n;for await(const x of xs){a=a+x;}return a;" = none
#guard fold? "let a:bigint=0n;for await(const x of xs){a=a+x;}return a;" = none

example : readJS (target "let a=0n;for await(const x of xs){a=a+x;}return\na;") = none :=
  by decide +kernel
example : readJS (target (intro := "async\nfunction")) = none := by decide +kernel
example : readJS (target (post := "return out===xs.reduce((s,y)\n=>s+y,0n);")) = none :=
  by decide +kernel
#guard readJS (target (post := "return out===xs.reduce((s,y)=>s+y);")) = none
#guard readJS (target (post := "return out===xs.map(x=>x).reduce((s,y)=>s+y,0n);")) = none
#guard readJS (target (post := "return true;")) = none
#guard readJS (target (intro := "function")) = none
#guard readJS ((target) ++ letters "f([]);") = none

end ECMA.AsyncArrayFold.ReadTests
