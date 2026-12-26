import RegExpExact

namespace ECMA.RegExp
open JSText

open Source

set_option maxHeartbeats 5500000
set_option maxRecDepth 7500

private def positiveBehindTS := letters "export function positiveBehind(text: string): boolean {
    return /(?<=(ab|a)+)c/.test(text);
}

function positiveBehind_ensures(input: string, result: boolean): boolean {
    return result === /ab?c/.test(input);
}
"
private def positiveBehindJS := letters "export function positiveBehind(text) {
    return /(?<=(ab|a)+)c/.test(text);
}
function positiveBehind_ensures(input, result) {
    return result === /ab?c/.test(input);
}
"

private def negativeBehindTS := letters "export function negativeBehind(text: string): boolean {
    return /(?<!a)b/.test(text);
}

function negativeBehind_ensures(input: string, result: boolean): boolean {
    return result === /(?:^|[^a])b/.test(input);
}
"
private def negativeBehindJS := letters "export function negativeBehind(text) {
    return /(?<!a)b/.test(text);
}
function negativeBehind_ensures(input, result) {
    return result === /(?:^|[^a])b/.test(input);
}
"

private def crossBehindTS := letters "export function crossBehind(text: string): boolean {
    return /a(?=b(?<=ab)c)b/.test(text);
}

function crossBehind_ensures(input: string, result: boolean): boolean {
    return result === /abc/.test(input);
}
"
private def crossBehindJS := letters "export function crossBehind(text) {
    return /a(?=b(?<=ab)c)b/.test(text);
}
function crossBehind_ensures(input, result) {
    return result === /abc/.test(input);
}
"

private def lineBehindTS := letters "export function lineBehind(text: string): boolean {
    return /(?<=^a+)b$/m.test(text);
}

function lineBehind_ensures(input: string, result: boolean): boolean {
    return result === /^a+b$/m.test(input);
}
"
private def lineBehindJS := letters "export function lineBehind(text) {
    return /(?<=^a+)b$/m.test(text);
}
function lineBehind_ensures(input, result) {
    return result === /^a+b$/m.test(input);
}
"

private def behindFaultTS := letters "export function behindFault(text: string): boolean {
    return /(?<!a)b/.test(text);
}

function behindFault_ensures(input: string, result: boolean): boolean {
    return result === /b/.test(input);
}
"
private def behindFaultJS := letters "export function behindFault(text) {
    return /(?<!a)b/.test(text);
}
function behindFault_ensures(input, result) {
    return result === /b/.test(input);
}
"

private def astralBehindFaultTS := letters "export function astralBehindFault(text: string): boolean {
    return /(?<=^.)x/u.test(text);
}

function astralBehindFault_ensures(input: string, result: boolean): boolean {
    return result === /(?<=^.)x/.test(input);
}
"
private def astralBehindFaultJS := letters "export function astralBehindFault(text) {
    return /(?<=^.)x/u.test(text);
}
function astralBehindFault_ensures(input, result) {
    return result === /(?<=^.)x/.test(input);
}
"

private theorem positiveBehind_case : ProgramCorrect positiveBehindTS positiveBehindJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem negativeBehind_case : ProgramCorrect negativeBehindTS negativeBehindJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem crossBehind_case : ProgramCorrect crossBehindTS crossBehindJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem lineBehind_case : ProgramCorrect lineBehindTS lineBehindJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : ∃ f, readPair behindFaultTS behindFaultJS = some f ∧
    ShortestFailure behindFaultTS behindFaultJS f [97,98] := by
  exact failure_pair (by decide +kernel)

example : (readPair behindFaultTS behindFaultJS).map
    (fun f => (f.returned [97,98], f.wanted [97,98])) = some (false,true) := by
  decide +kernel

example : ∃ f, readPair astralBehindFaultTS astralBehindFaultJS = some f ∧
    ShortestFailure astralBehindFaultTS astralBehindFaultJS f [55296,56320,120] := by
  exact failure_pair (by decide +kernel)

example : (readPair astralBehindFaultTS astralBehindFaultJS).map
    (fun f => (f.returned [55296,56320,120], f.wanted [55296,56320,120])) = some (true,false) := by
  decide +kernel


-- Lookbehind can inspect anchors and boundaries on either side of the
-- cursor. Unicode mode counts code points for individual matcher steps.
private def test (regex : String) (xs : Units) : Option Bool := do
  let (p,flags,[]) ← AheadReader.literal (letters regex) | none
  return p.testWith flags.unicode flags.multiline xs

example : test "/(?<=)/" [] = some true := by decide +kernel
example : test "/(?<!)/" [] = some false := by decide +kernel
example : test "/(?<=a$)\\n/m" [97,10] = some true := by decide +kernel
example : test "/(?<=a$)\\n/" [97,10] = some false := by decide +kernel
example : test "/(?<=a\\b) /" [97,32] = some true := by decide +kernel
example : test "/(?<=a\\B)b/" [97,98] = some true := by decide +kernel
example : test "/(?<=a\\b)b/" [97,98] = some false := by decide +kernel
example : test "/(?<=😀)x/u" [0xd83d,0xde00,120] = some true := by decide +kernel
example : test "/(?<=\\uDE00)x/u" [0xd83d,0xde00,120] = some false := by decide +kernel
example : test "/(?<=\\uDE00)x/" [0xd83d,0xde00,120] = some true := by decide +kernel
example : test "/(?<=\\uD83D)x/u" [0xd83d,120] = some true := by decide +kernel
example : test "/a(?=b(?<!ab)c)/" [97,98,99] = some false := by decide +kernel

example : AheadReader.literal (letters "/(?<=((a)|(b))+)c/") =
    AheadReader.literal (letters "/(?<=(?:(?:a)|(?:b))+)c/") := by decide +kernel

-- Lookbehind bodies are regular. They cannot themselves contain
-- lookaround, and no capture reference may be observed after either test.
example : ["/(?<=a(?=b))b/", "/(?<=(?<!b)a)c/", "/(?<=a)?/", "/(?<=a){2}/",
    "/(?:(?<=a)b)*/", "/(?<=a/", "/(?<!a))/", "/(?<a>b)/", "/(?<=(a))\\1/",
    "/(?<x>a)\\k<x>/", "/(a)\\12/", "/(a)\\1/u"
  ].all (fun raw => (AheadReader.literal (letters raw)).isNone) = true := by decide +kernel

end ECMA.RegExp
