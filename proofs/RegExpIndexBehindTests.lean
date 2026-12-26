import RegExpIndexProgram

namespace ECMA.RegExp.Index
open JSText

open Source

set_option maxHeartbeats 5500000
set_option maxRecDepth 7500

private def stickyBehindTS := letters "export function stickyBehind(text: string, start: number): number {
    const re = /(?<=a)b/y;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function stickyBehind_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
"
private def stickyBehindJS := letters "export function stickyBehind(text, start) {
    const re = /(?<=a)b/y;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function stickyBehind_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}
"

private def globalBehindTS := letters "export function globalBehind(text: string, start: number): number {
    const re = /(?<=(ab|a)+)c/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function globalBehind_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
"
private def globalBehindJS := letters "export function globalBehind(text, start) {
    const re = /(?<=(ab|a)+)c/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function globalBehind_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}
"

private def astralBehindTS := letters "export function astralBehind(text: string, start: number): number {
    const re = /(?<=😀)x/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function astralBehind_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
"
private def astralBehindJS := letters "export function astralBehind(text, start) {
    const re = /(?<=😀)x/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function astralBehind_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}
"

private def indexBehindFaultTS := letters "export function indexBehindFault(text: string, start: number): number {
    const re = /(?<!a)b/gy;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}

function indexBehindFault_ensures(input: string, from: number, result: number): boolean {
    return 0 < result && result <= input.length;
}
"
private def indexBehindFaultJS := letters "export function indexBehindFault(text, start) {
    const re = /(?<!a)b/gy;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}
function indexBehindFault_ensures(input, from, result) {
    return 0 < result && result <= input.length;
}
"

private theorem stickyBehind_case : ProgramCorrect stickyBehindTS stickyBehindJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair stickyBehindTS stickyBehindJS).map
    (fun f => f.returned [97,98] (.fromBig 1)) = some (.fromBig 2) := by
  decide +kernel

private theorem globalBehind_case : ProgramCorrect globalBehindTS globalBehindJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair globalBehindTS globalBehindJS).map
    (fun f => f.returned [97,97,98,99] (.fromBig 3)) = some (.fromBig 4) := by
  decide +kernel

private theorem astralBehind_case : ProgramCorrect astralBehindTS astralBehindJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair astralBehindTS astralBehindJS).map
    (fun f => f.returned [55357,56832,120] (.fromBig 2)) = some (.fromBig 3) := by
  decide +kernel

example : ∃ f, readPair indexBehindFaultTS indexBehindFaultJS = some f ∧
    ShortestFailure indexBehindFaultTS indexBehindFaultJS f [] (.ord 0) := by
  let f := (readPair indexBehindFaultTS indexBehindFaultJS).get (by decide +kernel)
  have parsed : readPair indexBehindFaultTS indexBehindFaultJS = some f := (Option.some_get _).symm
  exact ⟨f,parsed,exact_failure parsed (by unfold f; decide +kernel)⟩

example : (readPair indexBehindFaultTS indexBehindFaultJS).map
    (fun f => f.returned [] (.fromBig 0)) = some (.fromBig 0) := by
  decide +kernel


-- At 0 the same sticky pattern fails, so lastIndex resets to zero.
example : (readPair stickyBehindTS stickyBehindJS).map
    (fun f => f.returned [97,98] (.ord 0)) = some (.ord 0) := by decide +kernel

example : Parser.literal (letters "/(?<=((a)|(b))+)c/gy") =
    Parser.literal (letters "/(?<=(?:(?:a)|(?:b))+)c/gy") := by decide +kernel

example : ["/(?<=a(?=b))b/g", "/(?<=(?<!b)a)c/y", "/(?<=a)?/g", "/(?<=a){2}/g",
    "/(?:(?<=a)b)*/g", "/(?<=(a))\\1/uy", "/(?<x>a)\\k<x>/g", "/(a)\\1/g"
  ].all (fun raw => (Parser.literal (letters raw)).isNone) = true := by decide +kernel

end ECMA.RegExp.Index
