import RegExpExact
import RegExpIndexProgram
import RegExpPositionExact

namespace ECMA.RegExp
open JSText

open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

private def caseTokenTS := letters "export function caseToken(text: string): boolean {
    return /^ab+$/i.test(text);
}

function caseToken_ensures(input: string, result: boolean): boolean {
    return result === /^[Aa][bB]+$/.test(input);
}
"
private def caseTokenJS := letters "export function caseToken(text) {
    return /^ab+$/i.test(text);
}
function caseToken_ensures(input, result) {
    return result === /^[Aa][bB]+$/.test(input);
}
"

private def caseUnicodeTS := letters "export function caseUnicode(text: string): boolean {
    return /^[a-z]+$/iu.test(text);
}

function caseUnicode_ensures(input: string, result: boolean): boolean {
    return result === /^[a-zA-ZſK]+$/u.test(input);
}
"
private def caseUnicodeJS := letters "export function caseUnicode(text) {
    return /^[a-z]+$/iu.test(text);
}
function caseUnicode_ensures(input, result) {
    return result === /^[a-zA-ZſK]+$/u.test(input);
}
"

private def caseBoundaryTS := letters "export function caseBoundary(text: string): boolean {
    return /\\b/iu.test(text);
}

function caseBoundary_ensures(input: string, result: boolean): boolean {
    return result === /[a-zA-ZſK_0-9]/u.test(input);
}
"
private def caseBoundaryJS := letters "export function caseBoundary(text) {
    return /\\b/iu.test(text);
}
function caseBoundary_ensures(input, result) {
    return result === /[a-zA-ZſK_0-9]/u.test(input);
}
"

private def caseLongFaultTS := letters "export function caseLongFault(text: string): boolean {
    return /s/i.test(text);
}

function caseLongFault_ensures(input: string, result: boolean): boolean {
    return result === /s/iu.test(input);
}
"
private def caseLongFaultJS := letters "export function caseLongFault(text) {
    return /s/i.test(text);
}
function caseLongFault_ensures(input, result) {
    return result === /s/iu.test(input);
}
"

private def caseKelvinFaultTS := letters "export function caseKelvinFault(text: string): boolean {
    return /k/iu.test(text);
}

function caseKelvinFault_ensures(input: string, result: boolean): boolean {
    return result === /k/i.test(input);
}
"
private def caseKelvinFaultJS := letters "export function caseKelvinFault(text) {
    return /k/iu.test(text);
}
function caseKelvinFault_ensures(input, result) {
    return result === /k/i.test(input);
}
"

private def caseGlobalTS := letters "export function caseGlobal(text: string, start: number): number {
    const re = /\\b\\w+\\b/giu;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function caseGlobal_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
"
private def caseGlobalJS := letters "export function caseGlobal(text, start) {
    const re = /\\b\\w+\\b/giu;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function caseGlobal_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}
"

private def casePositionTS := letters "export function casePosition(text: string): number {
    return /(?<letter>K+)/iu.exec(text)?.index ?? -1;
}

function casePosition_ensures(input: string, result: number): boolean {
    return result === (input.match(/K/iu)?.index ?? -1);
}
"
private def casePositionJS := letters "export function casePosition(text) {
    return /(?<letter>K+)/iu.exec(text)?.index ?? -1;
}
function casePosition_ensures(input, result) {
    return result === (input.match(/K/iu)?.index ?? -1);
}
"

private def casePositionFaultTS := letters "export function casePositionFault(text: string): number {
    return text.match(/(?<letter>s)/iu)?.index ?? -1;
}

function casePositionFault_ensures(input: string, result: number): boolean {
    return (result >= 0) === /[sS]/u.test(input);
}
"
private def casePositionFaultJS := letters "export function casePositionFault(text) {
    return text.match(/(?<letter>s)/iu)?.index ?? -1;
}
function casePositionFault_ensures(input, result) {
    return (result >= 0) === /[sS]/u.test(input);
}
"

private theorem caseToken_case : ProgramCorrect caseTokenTS caseTokenJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem caseUnicode_case : ProgramCorrect caseUnicodeTS caseUnicodeJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem caseBoundary_case : ProgramCorrect caseBoundaryTS caseBoundaryJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem caseGlobal_case : Index.ProgramCorrect caseGlobalTS caseGlobalJS := by
  exact Index.decide_pair_iff.mp (by decide +kernel)

private theorem casePosition_case : Position.ProgramCorrect casePositionTS casePositionJS := by
  exact Position.decide_pair_iff.mp (by decide +kernel)

example : ∃ f, readPair caseLongFaultTS caseLongFaultJS = some f ∧
    ShortestFailure caseLongFaultTS caseLongFaultJS f [0x17f] := by
  exact failure_pair (by decide +kernel)

example : ∃ f, readPair caseKelvinFaultTS caseKelvinFaultJS = some f ∧
    ShortestFailure caseKelvinFaultTS caseKelvinFaultJS f [0x212a] := by
  exact failure_pair (by decide +kernel)

example : ∃ f, Position.readPair casePositionFaultTS casePositionFaultJS = some f ∧
    Position.ShortestFailure casePositionFaultTS casePositionFaultJS f [0x17f] := by
  exact Position.failure_pair (by decide +kernel)

example : (readPair caseLongFaultTS caseLongFaultJS).map
    (fun f => (f.returned [0x17f], f.wanted [0x17f])) = some (false,true) := by decide +kernel

example : (readPair caseKelvinFaultTS caseKelvinFaultJS).map
    (fun f => (f.returned [0x212a], f.wanted [0x212a])) = some (true,false) := by decide +kernel

-- Word boundaries, the lastIndex update and the first UTF-16 offset all
-- see the Unicode-only equivalents after a two-unit emoji.
example : (Index.readPair caseGlobalTS caseGlobalJS).map
    (fun f => f.returned [0xd83d,0xde00,0x17f,0x212a] (.ord 0)) =
    some (.fromBig 4) := by decide +kernel

example : (Position.readPair casePositionTS casePositionJS).map
    (fun f => (f.returned [0xd83d,0xde00,0x212a], f.other [0xd83d,0xde00,0x212a])) =
    some (2,some 2) := by decide +kernel

example : (Position.readPair casePositionFaultTS casePositionFaultJS).map
    (fun f => (f.returned [0x17f], f.wanted [0x17f])) = some (0,false) := by decide +kernel

-- Do not accept a change from Unicode folding to legacy folding on
-- either side of a TS/JS pair. Only their ASCII classifications coincide.
private def legacyJS := letters
  "export function caseLongFault(text) { return /s/i.test(text); }
   function caseLongFault_ensures(input, result) { return result === /s/i.test(input); }"

example : readPair caseLongFaultTS legacyJS = none := by decide +kernel

example : ["/a/ii", "/a/uiui", "/a/iv", "/ß/i", "/é/ui", "/Σ/iu", "/\\xC9/iu",
    "/[\\u0100-\\u01ff]/i", "/[a-ſ]/iu", "/[a-K]/iu", "/\\u{10400}/iu", "/\\p{L}/iu"
  ].all (fun raw => (AheadReader.literal (letters raw)).isNone) = true := by decide +kernel

-- The two-ordering automaton needs the same case projection on both
-- sides, even when the Unicode mode itself agrees.
example : Position.readJS (letters
  "export function f(t){return /k/iu.exec(t)?.index ?? -1;}
   function f_ensures(s,y){return y === (s.match(/k/u)?.index ?? -1);}") = none := by decide +kernel

end ECMA.RegExp
