import AsyncArrayFindExact

namespace ECMA.AsyncArrayFind.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def findTS := letters "export async function arrayFind(xs: readonly bigint[], limit: bigint): Promise<bigint> {
    for await (const x of xs) {
        if (x > limit) {
            return x;
        }
    }
    return limit;
}

function arrayFind_ensures(xs: readonly bigint[], cutoff: bigint, result: bigint): boolean {
    return result === (xs.find(value => value >= cutoff + 1n) ?? cutoff);
}
"
private def findJS := letters "export async function arrayFind(xs, limit) {
    for await (const x of xs) {
        if (x > limit) {
            return x;
        }
    }
    return limit;
}
function arrayFind_ensures(xs, cutoff, result) {
    return result === (xs.find(value => value >= cutoff + 1n) ?? cutoff);
}
"
private def breakTS := letters "export async function arrayBreak(xs: readonly bigint[]): Promise<bigint> {
    let found: bigint = -1n;
    for await (const item of xs) {
        if (item * item >= 25n) {
            found = item;
            break;
        }
    }
    return found;
}

function arrayBreak_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === (xs.find(x => x * x > 24n) ?? -1n);
}
"
private def breakJS := letters "export async function arrayBreak(xs) {
    let found = -1n;
    for await (const item of xs) {
        if (item * item >= 25n) {
            found = item;
            break;
        }
    }
    return found;
}
function arrayBreak_ensures(xs, result) {
    return result === (xs.find(x => x * x > 24n) ?? -1n);
}
"
private def brokenTS := letters "export async function arrayFindBroken(xs: readonly bigint[]): Promise<bigint> {
    for await (const x of xs) {
        if (x > 0n) {
            return x;
        }
    }
    return 0n;
}

function arrayFindBroken_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === (xs.find(x => x >= 0n) ?? 0n);
}
"
private def brokenJS := letters "export async function arrayFindBroken(xs) {
    for await (const x of xs) {
        if (x > 0n) {
            return x;
        }
    }
    return 0n;
}
function arrayFindBroken_ensures(xs, result) {
    return result === (xs.find(x => x >= 0n) ?? 0n);
}
"

example : ProgramCorrect findTS findJS := by
  apply proved_all <;> rfl'

example : ProgramCorrect breakTS breakJS := by
  apply proved_all <;> rfl'

private def broken : File :=
  let query := fun op => (⟨letters "x",.compare op (.var (letters "x")) (.big 0),.big 0⟩ : Query)
  ⟨letters "arrayFindBroken",letters "xs",none,none,query .gt,
    letters "xs",none,letters "result",query .ge⟩

private theorem shortest : ShortestFailure brokenTS brokenJS broken [0,1] 0 := by
  apply exact_failure <;> rfl'

example : ¬ ProgramCorrect brokenTS brokenJS := shortest.refutes
example : Execution [0,1] broken.mode (broken.test 0) (broken.initial 0) 1 := shortest.asyncExec
example : broken.wanted [0,1] 0 = 0 := by rfl'
example (x c : Int) : check brokenTS brokenJS [x] c = some true :=
  shortest.shorter [x] (by simp) c

private def source := letters "export async function f(xs:readonly bigint[]):Promise<bigint>{
for await(const x of xs){if(x===0n){return x;}}return 0n;}
function f_ensures(xs:readonly bigint[],r:bigint):boolean{return r===(xs.find(x=>false)??0n);}"

private def target (body := "for await(const x of xs){if(x===0n){return x;}}return 0n;")
    (post := "return r===(xs.find(x=>false)??0n);") :=
  letters ("export async function f(xs){" ++ body ++ "}function f_ensures(xs,r){" ++ post ++ "}")

-- Different predicates, but neither can produce a nonzero result.
example : ProgramCorrect source (target) := by
  apply proved_all <;> rfl'

-- Both these emissions would satisfy the value contract in isolation.
-- The pair must still preserve the exit style and source expressions.
example : readPair source (target
  "let r=0n;for await(const x of xs){if(x===0n){r=x;break;}}return r;") = none :=
  by decide +kernel
example : readPair source (target (post := "return r===(xs.find(x=>x===0n)??0n);")) = none :=
  by decide +kernel

private def body? (text : String) : Option (Option Ident × Query) := do
  let items ← Arrays.Methods.Reader.items (letters text)
  Reader.search false 200 (letters "xs") none items

example : body? "for(const x of xs){if(x===0n){return x;}}return 0n;" = none := by decide +kernel
example : body? "for await(const x of xs){if(x===0n){return 0n;}}return 0n;" = none :=
  by decide +kernel
example : body? "let y=0n;for await(const x of xs){if(x>0n){y=x;}}return y;" = none :=
  by decide +kernel
example : body? "let y=0n;for await(const x of xs){if(x>y){y=x;break;}}return y;" = none :=
  by decide +kernel
#guard body? "let y=0n;for await(const x of xs){if(x>0n){y=x;continue;}}return y;" = none
#guard body? "let y=0n;for await(const y of xs){if(y>0n){y=y;break;}}return y;" = none
#guard body? "let y=0n;for await(const x of xs){if(x>0n){x=y;break;}}return y;" = none
#guard body? "for await(const x of xs){if(x>0n){return x;}}return x;" = none
#guard body? "for await(const x of xs){if(x>z){return x;}}return 0n;" = none
#guard body? "for await(const x of ys){if(x>0n){return x;}}return 0n;" = none
#guard body? "for await(const xs of xs){if(xs>0n){return xs;}}return 0n;" = none
#guard body? "for await(const x of xs){if(x>0n){return x;}break;}return 0n;" = none

example : readJS (target (post := "return r===(xs.find(x=>x===0n)||1n);")) = none :=
  by decide +kernel
example : readJS (target "for await(const x of xs){if(x===0n){return\nx;}}return 0n;") = none :=
  by decide +kernel
#guard readJS (target (post := "return r===(xs.findLast(x=>true)??0n);")) = none
#guard readJS (target (post := "return r===(xs.find(x=>true)??x);")) = none
#guard readJS (target (post := "return r===xs.find(x=>true);")) = none
#guard readJS (target (post := "return true;")) = none
#guard readJS ((target) ++ letters "f([]);") = none

end ECMA.AsyncArrayFind.ReadTests
