import EcmaArraySortRead

namespace ECMA.Arrays.Sort.Tests
open Source
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

local macro "proveSort" : tactic =>
  `(tactic| (
    apply ECMA.Arrays.Sort.verify
    · rfl'
    · intro c x y h
      simp [Source.letters, Numeral.digit, Option.guard, ECMA.Arrays.Sort.File.rank, ECMA.Arrays.Sort.File.expected,
        ECMA.Arrays.Sort.Key.rank, ECMA.Arrays.Sort.Key.value, ECMA.Arrays.Indexed.Formula.value] at h ⊢
      first | exact h | omega | grind))

private def sortAscendingTS := letters "export function ascending(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSorted((a, b) => a < b ? -1 : a > b ? 1 : 0);
}

function ascending_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x <= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"
private def sortAscendingJS := letters "export function ascending(xs) {
    return xs.toSorted((a, b) => a < b ? -1 : a > b ? 1 : 0);
}
function ascending_ensures(xs, result) {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x <= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"

private def sortDescendingTS := letters "export function descending(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].sort((a, b) => a < b ? 1 : a > b ? -1 : 0);
}

function descending_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || -x <= -y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"
private def sortDescendingJS := letters "export function descending(xs) {
    return [...xs].sort((a, b) => a < b ? 1 : a > b ? -1 : 0);
}
function descending_ensures(xs, result) {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || -x <= -y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"

private def sortSquaredTS := letters "export function bySquare(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].sort((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0);
}

function bySquare_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x * x <= y * y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"
private def sortSquaredJS := letters "export function bySquare(xs) {
    return [...xs].sort((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0);
}
function bySquare_ensures(xs, result) {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x * x <= y * y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"

private def sortCaptureTS := letters "export function byScale(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSorted((a, b) => a * c + 1n < b * c + 1n ? 1 : a * c + 1n > b * c + 1n ? -1 : 0);
}

function byScale_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x * c >= y * c))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"
private def sortCaptureJS := letters "export function byScale(xs, c) {
    return xs.toSorted((a, b) => a * c + 1n < b * c + 1n ? 1 : a * c + 1n > b * c + 1n ? -1 : 0);
}
function byScale_ensures(xs, c, result) {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x * c >= y * c))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"

private def sortDirectionFaultTS := letters "export function wrongDirection(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSorted((a, b) => a < b ? -1 : a > b ? 1 : 0);
}

function wrongDirection_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x >= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"
private def sortDirectionFaultJS := letters "export function wrongDirection(xs) {
    return xs.toSorted((a, b) => a < b ? -1 : a > b ? 1 : 0);
}
function wrongDirection_ensures(xs, result) {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x >= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"

private def sortTiesFaultTS := letters "export function wrongTies(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].sort((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0);
}

function wrongTies_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x <= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"
private def sortTiesFaultJS := letters "export function wrongTies(xs) {
    return [...xs].sort((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0);
}
function wrongTies_ensures(xs, result) {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x <= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}
"

set_option linter.unusedSimpArgs false in
private theorem sortAscending_ok : ProgramCorrect sortAscendingTS sortAscendingJS := by
  proveSort

set_option linter.unusedSimpArgs false in
private theorem sortDescending_ok : ProgramCorrect sortDescendingTS sortDescendingJS := by
  proveSort

set_option linter.unusedSimpArgs false in
private theorem sortSquared_ok : ProgramCorrect sortSquaredTS sortSquaredJS := by
  proveSort

set_option linter.unusedSimpArgs false in
private theorem sortCapture_ok : ProgramCorrect sortCaptureTS sortCaptureJS := by
  proveSort

private theorem wrong_direction : ¬ ProgramCorrect sortDirectionFaultTS sortDirectionFaultJS := by
  apply failed_at [1,2] 0
  rfl'

private theorem wrong_ties : ¬ ProgramCorrect sortTiesFaultTS sortTiesFaultJS := by
  apply failed_at [2,-2] 0
  rfl'

example : (readPair sortSquaredTS sortSquaredJS).bind (fun f => f.output [2,-2,1,-1,2,0] 0)
    = some [0,1,-1,2,-2,2] := by decide +kernel

private def script (body : String) (rows counts : String)
    (before : String := " ") : List Nat := letters
  ("export function f(xs,c){return" ++ before ++ body ++
   ";} function f_ensures(xs,c,r){return r.length===xs.length&&" ++ rows ++ "&&" ++ counts ++ ";}")

private def orderedRows := "r.every((x,i)=>r.every((y,j)=>i>=j||x<=y))"
private def sameCounts := "xs.every(x=>xs.filter(y=>y===x).length===r.filter(z=>z===x).length)"
private def ascending := "xs.toSorted((a,b)=>a<b?-1:a>b?1:0)"

example : (readJS (script ascending orderedRows sameCounts)).isSome := by decide +kernel

example : ["xs.sort((a,b)=>a<b?-1:a>b?1:0)",
    "xs.toSorted()", "xs.toSorted((a,b)=>a-b)", "xs.toSorted((a,b)=>Number(a-b))",
    "xs.toSorted((a,b)=>a<b?-1:a>b?-1:0)", "xs.toSorted((a,b)=>a<b?-1:a>b?1:-1)",
    "xs.toSorted((a,b)=>a<b?-1n:a>b?1n:0n)", "xs.toSorted((a,b)=>a<b?-1:a>b?1:-0)",
    "xs.toSorted((a,b)=>a<b?-1:b>a?1:0)", "xs.toSorted((a,b)=>a<b?-1:a>c?1:0)",
    "xs.toSorted((a,b)=>a<c?-1:a>b?1:0)", "xs.toSorted((a,b)=>a<b?-1:a>+b?1:0)",
    "xs.toSorted((a,c)=>a<c?-1:a>c?1:0)", "xs.toSorted((a,a)=>a<a?-1:a>a?1:0)",
    "xs.toSorted((a,b)\n=>a<b?-1:a>b?1:0)", "xs.toSorted((a,b)=>++a<b?-1:a>b?1:0)",
    "xs.toSorted((a,b)=>d<d?-1:d>d?1:0)", "[. ..xs].sort((a,b)=>a<b?-1:a>b?1:0)",
    "[...xs,0n].sort((a,b)=>a<b?-1:a>b?1:0)"].all
    (fun body => (readJS (script body orderedRows sameCounts)).isNone) := by decide +kernel

example : ["r.every((x,i)=>r.every((y,j)=>j>=i||x<=y))",
    "r.every((x,i)=>r.every((y,j)=>i> =j||x<=y))",
    "r.every((x,i)=>r.every((y,i)=>i>=i||x<=y))",
    "r.every((x,i)=>r.every((c,j)=>i>=j||x<=c))",
    "r.every((x,i)=>r.every((y,j)=>i>=j||x<=x))",
    "r.every((x,i)=>xs.every((y,j)=>i>=j||x<=y))",
    "r.every((x,i)=>r.every((y,j)=>i>=j||x<=y+1n))"].all
    (fun rows => (readJS (script ascending rows sameCounts)).isNone) := by decide +kernel

example : ["true", "xs.every(x=>xs.filter(y=>y===x).length===xs.filter(z=>z===x).length)",
    "xs.every(x=>xs.filter(y=>y==x).length===r.filter(z=>z===x).length)",
    "xs.every(x=>xs.filter(x=>x===x).length===r.filter(z=>z===x).length)",
    "xs.every(x=>xs.filter(y=>y===x).length===r.filter(z=>z===z).length)"].all
    (fun counts => (readJS (script ascending orderedRows counts)).isNone) := by decide +kernel

example : readJS (script ascending orderedRows sameCounts "\n") = none := by decide +kernel

example : readPair sortAscendingTS (letters "export function ascending(xs) {
    return [...xs].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
}
function ascending_ensures(xs, result) {
    return result.length === xs.length
        && result.every((x, i) => result.every((y, j) => i >= j || x <= y))
        && xs.every(value => xs.filter(v => v === value).length === result.filter(v => v === value).length);
}") = none := by decide +kernel

example : (readPair sortTiesFaultTS sortTiesFaultJS).bind (fun f => f.output [1,-1] 0)
    = some [1,-1] := by rfl'
example : check sortTiesFaultTS sortTiesFaultJS [1,-1] 0 = some false := by rfl'

example : check sortTiesFaultTS sortTiesFaultJS [-1,1] 0 = some true := by rfl'

end ECMA.Arrays.Sort.Tests
