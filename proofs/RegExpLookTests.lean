import RegExpExact

namespace ECMA.RegExp
open JSText

open Source

set_option maxHeartbeats 5000000
set_option maxRecDepth 6500

private def positiveAheadTS := letters "export function positiveAhead(text: string): boolean {
    return /a(?=bc)b/.test(text);
}

function positiveAhead_ensures(input: string, result: boolean): boolean {
    return result === /abc/.test(input);
}
"
private def positiveAheadJS := letters "export function positiveAhead(text) {
    return /a(?=bc)b/.test(text);
}
function positiveAhead_ensures(input, result) {
    return result === /abc/.test(input);
}
"

private def negativeAheadTS := letters "export function negativeAhead(text: string): boolean {
    return /^(?!.*x)[a-z]*$/.test(text);
}

function negativeAhead_ensures(input: string, result: boolean): boolean {
    return result === /^[a-wy-z]*$/.test(input);
}
"
private def negativeAheadJS := letters "export function negativeAhead(text) {
    return /^(?!.*x)[a-z]*$/.test(text);
}
function negativeAhead_ensures(input, result) {
    return result === /^[a-wy-z]*$/.test(input);
}
"

private def nestedAheadTS := letters "export function nestedAhead(text: string): boolean {
    return /a(?=b(?!c))b/.test(text);
}

function nestedAhead_ensures(input: string, result: boolean): boolean {
    return result === /ab(?:[^c]|$)/.test(input);
}
"
private def nestedAheadJS := letters "export function nestedAhead(text) {
    return /a(?=b(?!c))b/.test(text);
}
function nestedAhead_ensures(input, result) {
    return result === /ab(?:[^c]|$)/.test(input);
}
"

private def bothAheadTS := letters "export function bothAhead(text: string): boolean {
    return /^(?=.*a)(?=.*b)[ab]+$/.test(text);
}

function bothAhead_ensures(input: string, result: boolean): boolean {
    return result === /^(?:a+b|b+a)[ab]*$/.test(input);
}
"
private def bothAheadJS := letters "export function bothAhead(text) {
    return /^(?=.*a)(?=.*b)[ab]+$/.test(text);
}
function bothAhead_ensures(input, result) {
    return result === /^(?:a+b|b+a)[ab]*$/.test(input);
}
"

private def aheadFaultTS := letters "export function aheadFault(text: string): boolean {
    return /^(?!ab)a/.test(text);
}

function aheadFault_ensures(input: string, result: boolean): boolean {
    return result === /^a/.test(input);
}
"
private def aheadFaultJS := letters "export function aheadFault(text) {
    return /^(?!ab)a/.test(text);
}
function aheadFault_ensures(input, result) {
    return result === /^a/.test(input);
}
"

private def overlapFaultTS := letters "export function overlapFault(text: string): boolean {
    return /a(?=b)c/.test(text);
}

function overlapFault_ensures(input: string, result: boolean): boolean {
    return result === /ac/.test(input);
}
"
private def overlapFaultJS := letters "export function overlapFault(text) {
    return /a(?=b)c/.test(text);
}
function overlapFault_ensures(input, result) {
    return result === /ac/.test(input);
}
"

private theorem positiveAhead_case : ProgramCorrect positiveAheadTS positiveAheadJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem negativeAhead_case : ProgramCorrect negativeAheadTS negativeAheadJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem nestedAhead_case : ProgramCorrect nestedAheadTS nestedAheadJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem bothAhead_case : ProgramCorrect bothAheadTS bothAheadJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : ∃ f, readPair aheadFaultTS aheadFaultJS = some f ∧
    ShortestFailure aheadFaultTS aheadFaultJS f [97,98] := by
  exact failure_pair (by decide +kernel)

example : (readPair aheadFaultTS aheadFaultJS).map
    (fun f => (f.returned [97,98], f.wanted [97,98])) = some (false,true) := by decide +kernel

example : ∃ f, readPair overlapFaultTS overlapFaultJS = some f ∧
    ShortestFailure overlapFaultTS overlapFaultJS f [97,99] := by
  exact failure_pair (by decide +kernel)

example : (readPair overlapFaultTS overlapFaultJS).map
    (fun f => (f.returned [97,99], f.wanted [97,99])) = some (false,true) := by decide +kernel

-- A negative assertion succeeds only when the body has no successful run.
-- The assertion does not consume its body, and it can inspect the empty suffix.
private def test (regex : String) (xs : Units) : Option Bool := do
  let (p,flags,[]) ← AheadReader.literal (letters regex) | none
  return p.testWith flags.unicode flags.multiline xs

example : test "/(?=)/" [] = some true := by decide +kernel
example : test "/(?!)/" [] = some false := by decide +kernel
example : test "/(?=a)a/" [97] = some true := by decide +kernel
example : test "/(?=a)b/" [97,98] = some false := by decide +kernel
example : test "/(?=a|b)b/" [98] = some true := by decide +kernel
example : test "/ab(?=$)/m" [97,98,10] = some true := by decide +kernel
example : test "/a(?=\\b) /" [97,32] = some true := by decide +kernel
example : test "/(?=😀).$/u" [0xd83d,0xde00] = some true := by decide +kernel
example : test "/(?!😀).$/u" [0xd83d,0xde00] = some false := by decide +kernel

example : ["/(?=a)?/", "/(?!a){2}/", "/((?=a)a)*/", "/(?<=a)+b/", "/(?<!a)*b/",
    "/(?=a/", "/(?!a))/", "/(?<x>a)/", "/(?=(a))\\1/", "/(?=a)/g"
  ].all (fun raw => (AheadReader.literal (letters raw)).isNone) = true := by decide +kernel

end ECMA.RegExp
