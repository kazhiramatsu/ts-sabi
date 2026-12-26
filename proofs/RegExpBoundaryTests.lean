import RegExpBoundary
import RegExpExact
import RegExpIndexExact

namespace ECMA.RegExp
open JSText

open Source

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private def hasWordTS := letters "export function hasWord(text: string): boolean {
    return /\\b/u.test(text);
}

function hasWord_ensures(input: string, result: boolean): boolean {
    return result === /\\w/.test(input);
}
"
private def hasWordJS := letters "export function hasWord(text) {
    return /\\b/u.test(text);
}
function hasWord_ensures(input, result) {
    return result === /\\w/.test(input);
}
"

private def wordTokenTS := letters "export function wordToken(text: string): boolean {
    return /\\bcat\\b/u.test(text);
}

function wordToken_ensures(input: string, result: boolean): boolean {
    return result === /(?:^|\\W)cat(?:$|\\W)/u.test(input);
}
"
private def wordTokenJS := letters "export function wordToken(text) {
    return /\\bcat\\b/u.test(text);
}
function wordToken_ensures(input, result) {
    return result === /(?:^|\\W)cat(?:$|\\W)/u.test(input);
}
"

private def insideWordTS := letters "export function insideWord(text: string): boolean {
    return /\\Bcat\\B/.test(text);
}

function insideWord_ensures(input: string, result: boolean): boolean {
    return result === /\\wcat\\w/.test(input);
}
"
private def insideWordJS := letters "export function insideWord(text) {
    return /\\Bcat\\B/.test(text);
}
function insideWord_ensures(input, result) {
    return result === /\\wcat\\w/.test(input);
}
"

private def lineWordTS := letters "export function lineWord(text: string): boolean {
    return /^\\b[0-9]+\\b$/mu.test(text);
}

function lineWord_ensures(input: string, result: boolean): boolean {
    return result === /^\\d+$/m.test(input);
}
"
private def lineWordJS := letters "export function lineWord(text) {
    return /^\\b[0-9]+\\b$/mu.test(text);
}
function lineWord_ensures(input, result) {
    return result === /^\\d+$/m.test(input);
}
"

private def wordFaultTS := letters "export function wordFault(text: string): boolean {
    return /\\bcat\\b/.test(text);
}

function wordFault_ensures(input: string, result: boolean): boolean {
    return result === /cat/.test(input);
}
"
private def wordFaultJS := letters "export function wordFault(text) {
    return /\\bcat\\b/.test(text);
}
function wordFault_ensures(input, result) {
    return result === /cat/.test(input);
}
"

private def innerPairFaultTS := letters "export function innerPairFault(text: string): boolean {
    return /\\B/u.test(text);
}

function innerPairFault_ensures(input: string, result: boolean): boolean {
    return result === /\\B/.test(input);
}
"
private def innerPairFaultJS := letters "export function innerPairFault(text) {
    return /\\B/u.test(text);
}
function innerPairFault_ensures(input, result) {
    return result === /\\B/.test(input);
}
"

private def nextWordTS := letters "export function nextWord(text: string, start: number): number {
    const re = /\\b\\w+\\b/gu;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}

function nextWord_ensures(input: string, from: number, result: number): boolean {
    return result >= 0 && result <= input.length;
}
"
private def nextWordJS := letters "export function nextWord(text, start) {
    const re = /\\b\\w+\\b/gu;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}
function nextWord_ensures(input, from, result) {
    return result >= 0 && result <= input.length;
}
"

private theorem hasWord_case : ProgramCorrect hasWordTS hasWordJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem wordToken_case : ProgramCorrect wordTokenTS wordTokenJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem insideWord_case : ProgramCorrect insideWordTS insideWordJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem lineWord_case : ProgramCorrect lineWordTS lineWordJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : ∃ f, readPair wordFaultTS wordFaultJS = some f ∧
    ShortestFailure wordFaultTS wordFaultJS f [48,99,97,116] := by
  exact failure_pair (by decide +kernel)

example : (readPair wordFaultTS wordFaultJS).map
    (fun f => (f.returned [48,99,97,116], f.wanted [48,99,97,116])) = some (false,true) := by decide +kernel

example : ∃ f, readPair innerPairFaultTS innerPairFaultJS = some f ∧
    ShortestFailure innerPairFaultTS innerPairFaultJS f [48,0xd800,0xdc00,48] := by
  exact failure_pair (by decide +kernel)

example : (readPair innerPairFaultTS innerPairFaultJS).map
    (fun f => (f.returned [48,0xd800,0xdc00,48], f.wanted [48,0xd800,0xdc00,48])) = some (false,true) := by decide +kernel

private theorem nextWord_case : Index.ProgramCorrect nextWordTS nextWordJS := by
  exact Index.decide_pair_iff.mp (by decide +kernel)

example : (Index.readPair nextWordTS nextWordJS).map
    (fun f => f.returned [97,32,98,98] (.ord 0)) = some (.fromBig 4) := by decide +kernel

-- Bracketed backspace is not the boundary assertion. Non-Unicode
-- bracketed backslash-B is the identity escape of ASCII B.
example : (Reader.literal (letters "/[\\b]/")).map (fun q => q.1.test [8]) =
    some true := by decide +kernel
example : (Reader.literal (letters "/[\\B]/")).map (fun q => q.1.test [66]) =
    some true := by decide +kernel

example : ["/[\\B]/u", "/\\b*/", "/\\B?/", "/\\b{1}/u"].all
    (fun raw => (Reader.scanLiteral (letters raw)).isNone) = true := by decide +kernel

end ECMA.RegExp
