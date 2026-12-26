import RegExpExact

namespace ECMA.RegExp
open JSText

open Source

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private def emojiPointTS := letters "export function emojiPoint(text: string): boolean {
    return /^😀+$/u.test(text);
}

function emojiPoint_ensures(input: string, result: boolean): boolean {
    return result === /^(?:\\uD83D\\uDE00)+$/.test(input);
}
"
private def emojiPointJS := letters "export function emojiPoint(text) {
    return /^😀+$/u.test(text);
}
function emojiPoint_ensures(input, result) {
    return result === /^(?:\\uD83D\\uDE00)+$/.test(input);
}
"

private def singlePointTS := letters "export function singlePoint(text: string): boolean {
    return /^.$/su.test(text);
}

function singlePoint_ensures(input: string, result: boolean): boolean {
    return result === /^(?:[\\uD800-\\uDBFF][\\uDC00-\\uDFFF]|[^])$/.test(input);
}
"
private def singlePointJS := letters "export function singlePoint(text) {
    return /^.$/su.test(text);
}
function singlePoint_ensures(input, result) {
    return result === /^(?:[\\uD800-\\uDBFF][\\uDC00-\\uDFFF]|[^])$/.test(input);
}
"

private def lineTokenTS := letters "export function lineToken(text: string): boolean {
    return /^ab$/m.test(text);
}

function lineToken_ensures(input: string, result: boolean): boolean {
    return result === /(?:^|[\\n\\r\\u2028\\u2029])ab(?:$|[\\n\\r\\u2028\\u2029])/.test(input);
}
"
private def lineTokenJS := letters "export function lineToken(text) {
    return /^ab$/m.test(text);
}
function lineToken_ensures(input, result) {
    return result === /(?:^|[\\n\\r\\u2028\\u2029])ab(?:$|[\\n\\r\\u2028\\u2029])/.test(input);
}
"

private def emojiRangeTS := letters "export function emojiRange(text: string): boolean {
    return /^[\\u{1F600}-\\u{1F64F}]$/u.test(text);
}

function emojiRange_ensures(input: string, result: boolean): boolean {
    return result === /^\\uD83D[\\uDE00-\\uDE4F]$/.test(input);
}
"
private def emojiRangeJS := letters "export function emojiRange(text) {
    return /^[\\u{1F600}-\\u{1F64F}]$/u.test(text);
}
function emojiRange_ensures(input, result) {
    return result === /^\\uD83D[\\uDE00-\\uDE4F]$/.test(input);
}
"

private def pointFaultTS := letters "export function pointFault(text: string): boolean {
    return /^.$/su.test(text);
}

function pointFault_ensures(input: string, result: boolean): boolean {
    return result === /^.$/s.test(input);
}
"
private def pointFaultJS := letters "export function pointFault(text) {
    return /^.$/su.test(text);
}
function pointFault_ensures(input, result) {
    return result === /^.$/s.test(input);
}
"

private def lineFaultTS := letters "export function lineFault(text: string): boolean {
    return /^a$/m.test(text);
}

function lineFault_ensures(input: string, result: boolean): boolean {
    return result === /^a$/.test(input);
}
"
private def lineFaultJS := letters "export function lineFault(text) {
    return /^a$/m.test(text);
}
function lineFault_ensures(input, result) {
    return result === /^a$/.test(input);
}
"

private def loneFaultTS := letters "export function loneFault(text: string): boolean {
    return /\\uD800/u.test(text);
}

function loneFault_ensures(input: string, result: boolean): boolean {
    return result === /\\uD800/.test(input);
}
"
private def loneFaultJS := letters "export function loneFault(text) {
    return /\\uD800/u.test(text);
}
function loneFault_ensures(input, result) {
    return result === /\\uD800/.test(input);
}
"

private theorem emojiPoint_case : ProgramCorrect emojiPointTS emojiPointJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem singlePoint_case : ProgramCorrect singlePointTS singlePointJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem lineToken_case : ProgramCorrect lineTokenTS lineTokenJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem emojiRange_case : ProgramCorrect emojiRangeTS emojiRangeJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example :
    ∃ f, readPair pointFaultTS pointFaultJS = some f ∧
      ShortestFailure pointFaultTS pointFaultJS f [0xd800,0xdc00] ∧
      f.returned [0xd800,0xdc00] = true ∧ f.wanted [0xd800,0xdc00] = false := by
  let f := (readPair pointFaultTS pointFaultJS).get (by decide +kernel)
  have parsed : readPair pointFaultTS pointFaultJS = some f := (Option.some_get _).symm
  exact ⟨f, parsed, exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel, by unfold f; decide +kernel⟩

example :
    ∃ f, readPair lineFaultTS lineFaultJS = some f ∧
      ShortestFailure lineFaultTS lineFaultJS f [10,97] ∧
      f.returned [10,97] = true ∧ f.wanted [10,97] = false := by
  let f := (readPair lineFaultTS lineFaultJS).get (by decide +kernel)
  have parsed : readPair lineFaultTS lineFaultJS = some f := (Option.some_get _).symm
  exact ⟨f, parsed, exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel, by unfold f; decide +kernel⟩

example :
    ∃ f, readPair loneFaultTS loneFaultJS = some f ∧
      ShortestFailure loneFaultTS loneFaultJS f [0xd800,0xdc00] ∧
      f.returned [0xd800,0xdc00] = false ∧ f.wanted [0xd800,0xdc00] = true := by
  let f := (readPair loneFaultTS loneFaultJS).get (by decide +kernel)
  have parsed : readPair loneFaultTS loneFaultJS = some f := (Option.some_get _).symm
  exact ⟨f, parsed, exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel, by unfold f; decide +kernel⟩


-- Surrogate pairs combine only in Unicode mode. The scanner combines
-- adjacent fixed-width escapes in that mode, but not adjacent braced ones.
example : decode true [0xd800, 0xd83d, 0xde00, 0xdc01, 0xd800] =
    [0xd800, 0x1f600, 0xdc01, 0xd800] := by decide +kernel

example : decode false [0xd83d, 0xde00] = [0xd83d, 0xde00] := by decide +kernel

private def patternOf (s : String) := (Reader.scanLiteral (letters s)).map Prod.fst

example : patternOf "/😀/u" = patternOf "/\\uD83D\\uDE00/u" := by decide +kernel
example : patternOf "/😀/u" = patternOf "/\\u{1F600}/u" := by decide +kernel
example : patternOf "/😀/u" ≠ patternOf "/\\u{D83D}\\u{DE00}/u" := by decide +kernel

example : ["/x/uu", "/x/mm", "/x/msuim", "/x/gu", "/x/sy", "/x/vu",
    "/\\u{}/u", "/\\u{110000}/u", "/\\u{1f600/u", "/\\u{0x61}/u",
    "/\\u{D800}/", "/\\p{L}/u", "/\\-/u", "/[😀-a]/u", "/\\012/u"
  ].all (fun text => (Reader.scanLiteral (letters text)).isNone) = true := by decide +kernel

-- Omitting u or m in the emitted code changes the contract.
private def noPointJS := letters
  "export function pointFault(text) { return /^.$/s.test(text); }
   function pointFault_ensures(input, result) { return result === /^.$/s.test(input); }"
private def noLineJS := letters
  "export function lineFault(text) { return /^a$/.test(text); }
   function lineFault_ensures(input, result) { return result === /^a$/.test(input); }"

example : readPair pointFaultTS noPointJS = none := by decide +kernel
example : readPair lineFaultTS noLineJS = none := by decide +kernel

-- CR and LF are distinct line terminators. A position between them
-- satisfies both assertions in multiline mode.
example : (readJS lineFaultJS).map (fun f => f.returned [13,10,97,13,10]) = some true :=
  by decide +kernel
example : (readJS lineFaultJS).map (fun f => f.wanted [97,10]) = some false :=
  by decide +kernel

end ECMA.RegExp
