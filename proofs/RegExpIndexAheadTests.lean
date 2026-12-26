import RegExpIndexProgram

namespace ECMA.RegExp.Index
open JSText

open Source

set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

private def stickyAheadTS := letters "export function stickyAhead(text: string, start: number): number {
    const re = /(?=😀)/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function stickyAhead_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
"
private def stickyAheadJS := letters "export function stickyAhead(text, start) {
    const re = /(?=😀)/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function stickyAhead_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}
"

private def globalAheadTS := letters "export function globalAhead(text: string, start: number): number {
    const re = /a(?=b(?!c))b/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function globalAhead_ensures(input: string, from: number, result: number): boolean {
    return result >= 0 && result <= input.length;
}
"
private def globalAheadJS := letters "export function globalAhead(text, start) {
    const re = /a(?=b(?!c))b/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function globalAhead_ensures(input, from, result) {
    return result >= 0 && result <= input.length;
}
"

private def indexAheadFaultTS := letters "export function indexAheadFault(text: string, start: number): number {
    const re = /(?=a)/gy;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}

function indexAheadFault_ensures(input: string, from: number, result: number): boolean {
    return 0 < result && result <= input.length;
}
"
private def indexAheadFaultJS := letters "export function indexAheadFault(text, start) {
    const re = /(?=a)/gy;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}
function indexAheadFault_ensures(input, from, result) {
    return 0 < result && result <= input.length;
}
"

private def endAheadTS := letters "export function endAhead(text: string, start: number): number {
    const re = /(?!.)/gsu;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function endAhead_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
"
private def endAheadJS := letters "export function endAhead(text, start) {
    const re = /(?!.)/gsu;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function endAhead_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}
"

private theorem stickyAhead_case : ProgramCorrect stickyAheadTS stickyAheadJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem globalAhead_case : ProgramCorrect globalAheadTS globalAheadJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : ∃ f, readPair indexAheadFaultTS indexAheadFaultJS = some f ∧
    ShortestFailure indexAheadFaultTS indexAheadFaultJS f [] (.ord 0) := by
  let f := (readPair indexAheadFaultTS indexAheadFaultJS).get (by decide +kernel)
  have parsed : readPair indexAheadFaultTS indexAheadFaultJS = some f := (Option.some_get _).symm
  exact ⟨f,parsed,exact_failure parsed (by unfold f; decide +kernel)⟩

private theorem endAhead_case : ProgramCorrect endAheadTS endAheadJS := by
  exact decide_pair_iff.mp (by decide +kernel)

-- Zero-width success starts at the matched code point. A low-surrogate
-- offset of one designates the pair beginning at code unit zero.
example : (readPair stickyAheadTS stickyAheadJS).map
    (fun f => f.returned [0xd83d,0xde00] (.fromBig 1)) = some (.ord 0) := by decide +kernel

-- Skip abc because the nested negative assertion fails, then match ab.
example : (readPair globalAheadTS globalAheadJS).map
    (fun f => f.returned [97,98,99,97,98] (.ord 0)) = some (.fromBig 5) := by decide +kernel

-- Pin the actual parser result used by the all-input theorem. See also
-- the standalone engine comparison in differential/regexp-lookahead.js.
example : ∃ f, readPair endAheadTS endAheadJS = some f ∧
    ∀ xs : Units, f.returned xs (.ord 0) = .fromBig xs.length := by
  let f := (readPair endAheadTS endAheadJS).get (by decide +kernel)
  have parsed : readPair endAheadTS endAheadJS = some f := (Option.some_get _).symm
  have matcher : f.matcher = endMatcher := by unfold f; decide +kernel
  have once : f.moreCalls = 0 := by unfold f; decide +kernel
  refine ⟨f,parsed,?_⟩
  intro xs
  rw [File.returned, File.execute, matcher, once, Matcher.tests, endMatcher_test]

example : (readPair endAheadTS endAheadJS).map
    (fun f => f.returned [0xd800,0xdc00] (.ord 0)) = some (.fromBig 2) := by decide +kernel

example : ["/(?=a)?/g", "/(?!a){1}/uy", "/(?:(?=a)a)*/g", "/(?<=x)?/g", "/(?=a)/gii"].all
    (fun raw => (Parser.literal (letters raw)).isNone) = true := by decide +kernel

end ECMA.RegExp.Index
