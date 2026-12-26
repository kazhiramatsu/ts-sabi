import RegExpIndexProgram

namespace ECMA.RegExp.Index
open JSText

open Source

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

private def repeatGlobalTS := letters "export function repeatGlobal(text: string, start: number): number {
    const re = /a+?/g;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}

function repeatGlobal_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
"
private def repeatGlobalJS := letters "export function repeatGlobal(text, start) {
    const re = /a+?/g;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}
function repeatGlobal_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}
"

private def stickyPairTS := letters "export function stickyPair(text: string, start: number): number {
    const re = /😀|x/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function stickyPair_ensures(input: string, from: number, result: number): boolean {
    return result >= 0 && result <= input.length;
}
"
private def stickyPairJS := letters "export function stickyPair(text, start) {
    const re = /😀|x/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function stickyPair_ensures(input, from, result) {
    return result >= 0 && result <= input.length;
}
"

private def greedyGlobalTS := letters "export function greedyGlobal(text: string, start: number): number {
    const re = /a{1,3}/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function greedyGlobal_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
"
private def greedyGlobalJS := letters "export function greedyGlobal(text, start) {
    const re = /a{1,3}/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function greedyGlobal_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}
"

private def globalIndexFaultTS := letters "export function globalIndexFault(text: string, start: number): number {
    const re = /x*/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function globalIndexFault_ensures(input: string, from: number, result: number): boolean {
    return 0 < result && result <= input.length;
}
"
private def globalIndexFaultJS := letters "export function globalIndexFault(text, start) {
    const re = /x*/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function globalIndexFault_ensures(input, from, result) {
    return 0 < result && result <= input.length;
}
"

private def stickyBoundFaultTS := letters "export function stickyBoundFault(text: string, start: number): number {
    const re = /^ab$/my;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function stickyBoundFault_ensures(input: string, from: number, result: number): boolean {
    return result >= 0 && result < input.length;
}
"
private def stickyBoundFaultJS := letters "export function stickyBoundFault(text, start) {
    const re = /^ab$/my;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function stickyBoundFault_ensures(input, from, result) {
    return result >= 0 && result < input.length;
}
"

private theorem repeatGlobal_case : ProgramCorrect repeatGlobalTS repeatGlobalJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem stickyPair_case : ProgramCorrect stickyPairTS stickyPairJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem greedyGlobal_case : ProgramCorrect greedyGlobalTS greedyGlobalJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : ∃ f, readPair globalIndexFaultTS globalIndexFaultJS = some f ∧
    ShortestFailure globalIndexFaultTS globalIndexFaultJS f [] (.ord 0) := by
  let f := (readPair globalIndexFaultTS globalIndexFaultJS).get (by decide +kernel)
  have parsed : readPair globalIndexFaultTS globalIndexFaultJS = some f := (Option.some_get _).symm
  exact ⟨f,parsed,exact_failure parsed (by unfold f; decide +kernel)⟩

example : ∃ f, readPair stickyBoundFaultTS stickyBoundFaultJS = some f ∧
    ShortestFailure stickyBoundFaultTS stickyBoundFaultJS f [] (.ord 0) := by
  let f := (readPair stickyBoundFaultTS stickyBoundFaultJS).get (by decide +kernel)
  have parsed : readPair stickyBoundFaultTS stickyBoundFaultJS = some f := (Option.some_get _).symm
  exact ⟨f,parsed,exact_failure parsed (by unfold f; decide +kernel)⟩

example : (readPair repeatGlobalTS repeatGlobalJS).map
    (fun f => f.returned [97,97,97] (.ord 0)) = some (.fromBig 2) := by decide +kernel
example : (readPair greedyGlobalTS greedyGlobalJS).map
    (fun f => f.returned [97,97,97] (.ord 0)) = some (.fromBig 3) := by decide +kernel
example : (readPair stickyPairTS stickyPairJS).map
    (fun f => f.returned [0xd83d,0xde00,120] (.fromBig 1)) = some (.fromBig 2) := by decide +kernel

-- Independent execution of emitted code cannot omit or swap a call.
private def missingCall := letters "export function repeatGlobal(text, start) {
    const re = /a+?/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}
function repeatGlobal_ensures(input, from, result) {
    return 0 <= result && result <= input.length;
}"
example : readPair repeatGlobalTS missingCall = none := by decide +kernel
example : readPair repeatGlobalTS greedyGlobalJS = none := by decide +kernel
example : readJS repeatGlobalTS = none := by decide +kernel
example : readTS repeatGlobalJS = none := by decide +kernel

private def source (init : String) (arg : String := "s")
    (out : String := "re.lastIndex") (op : String := "&&") :=
  letters ("export function f(s, i){const re=" ++ init ++
    ";re.lastIndex=i;re.test(" ++ arg ++ ");return " ++ out ++
    ";}function f_ensures(s,i,y){return 0<=y " ++ op ++ " y<=s.length;}")

example : (readJS (source "/a/g")).isSome = true := by decide +kernel
example : (readJS (source "/a/gy")).isSome = true := by decide +kernel
example : readJS (source "/a/") = none := by decide +kernel
example : readJS (source "/a/guu") = none := by decide +kernel
example : readJS (source "/a/g" "i") = none := by decide +kernel
example : readJS (source "/a/y" "s" "i") = none := by decide +kernel
example : readJS (source "/a/y" "s" "\nre.lastIndex") = none := by decide +kernel
example : readJS (source "/a/y" "s" "re.lastIndex" "& &") = none := by decide +kernel
example : readJS (source "/a/y" "s" "re.lastIndex" "||") = none := by decide +kernel

end ECMA.RegExp.Index
