import RegExpPositionExact

namespace ECMA.RegExp.Position
open JSText Index

open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

private def samePositionTS := letters "export function samePosition(text: string): number {
    return /(?<run>a+)/.exec(text)?.index ?? -1;
}

function samePosition_ensures(input: string, result: number): boolean {
    return result === (input.match(/a/)?.index ?? -1);
}
"
private def samePositionJS := letters "export function samePosition(text) {
    return /(?<run>a+)/.exec(text)?.index ?? -1;
}
function samePosition_ensures(input, result) {
    return result === (input.match(/a/)?.index ?? -1);
}
"

private def extraPositionTS := letters "export function extraPosition(text: string): number {
    return text.match(/a|(?<=a)b/)?.index ?? -1;
}

function extraPosition_ensures(input: string, result: number): boolean {
    return result === (/a/.exec(input)?.index ?? -1);
}
"
private def extraPositionJS := letters "export function extraPosition(text) {
    return text.match(/a|(?<=a)b/)?.index ?? -1;
}
function extraPosition_ensures(input, result) {
    return result === (/a/.exec(input)?.index ?? -1);
}
"

private def orderPositionTS := letters "export function orderPosition(text: string): number {
    return /(?<span>ab)|b/.exec(text)?.index ?? -1;
}

function orderPosition_ensures(input: string, result: number): boolean {
    return result === (input.match(/a(?=b)|b/)?.index ?? -1);
}
"
private def orderPositionJS := letters "export function orderPosition(text) {
    return /(?<span>ab)|b/.exec(text)?.index ?? -1;
}
function orderPosition_ensures(input, result) {
    return result === (input.match(/a(?=b)|b/)?.index ?? -1);
}
"

private def orderPositionFaultTS := letters "export function orderPositionFault(text: string): number {
    return /(?<pair>ab)|b/.exec(text)?.index ?? -1;
}

function orderPositionFault_ensures(input: string, result: number): boolean {
    return result === (input.match(/b/)?.index ?? -1);
}
"
private def orderPositionFaultJS := letters "export function orderPositionFault(text) {
    return /(?<pair>ab)|b/.exec(text)?.index ?? -1;
}
function orderPositionFault_ensures(input, result) {
    return result === (input.match(/b/)?.index ?? -1);
}
"

private def behindPositionFaultTS := letters "export function behindPositionFault(text: string): number {
    return text.match(/(?<=a)b/)?.index ?? -1;
}

function behindPositionFault_ensures(input: string, result: number): boolean {
    return result === (/ab/.exec(input)?.index ?? -1);
}
"
private def behindPositionFaultJS := letters "export function behindPositionFault(text) {
    return text.match(/(?<=a)b/)?.index ?? -1;
}
function behindPositionFault_ensures(input, result) {
    return result === (/ab/.exec(input)?.index ?? -1);
}
"

private def onlyPositionFaultTS := letters "export function onlyPositionFault(text: string): number {
    return /x/.exec(text)?.index ?? -1;
}

function onlyPositionFault_ensures(input: string, result: number): boolean {
    return result === (input.match(/a/)?.index ?? -1);
}
"
private def onlyPositionFaultJS := letters "export function onlyPositionFault(text) {
    return /x/.exec(text)?.index ?? -1;
}
function onlyPositionFault_ensures(input, result) {
    return result === (input.match(/a/)?.index ?? -1);
}
"

private def multilinePositionFaultTS := letters "export function multilinePositionFault(text: string): number {
    return /^a/m.exec(text)?.index ?? -1;
}

function multilinePositionFault_ensures(input: string, result: number): boolean {
    return result === (/a/m.exec(input)?.index ?? -1);
}
"
private def multilinePositionFaultJS := letters "export function multilinePositionFault(text) {
    return /^a/m.exec(text)?.index ?? -1;
}
function multilinePositionFault_ensures(input, result) {
    return result === (/a/m.exec(input)?.index ?? -1);
}
"

private def unequalPositionTS := letters "export function unequalPosition(text: string): number {
    return /(?:)/.exec(text)?.index ?? -1;
}

function unequalPosition_ensures(input: string, result: number): boolean {
    return result !== (input.match(/[]/)?.index ?? -1);
}
"
private def unequalPositionJS := letters "export function unequalPosition(text) {
    return /(?:)/.exec(text)?.index ?? -1;
}
function unequalPosition_ensures(input, result) {
    return result !== (input.match(/[]/)?.index ?? -1);
}
"

private theorem samePosition_case : ProgramCorrect samePositionTS samePositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair samePositionTS samePositionJS).map (fun f =>
    let xs := [97,97]
    (f.returned xs, f.other xs, f.wanted xs)) = some (0,some (0),true) := by
  decide +kernel

private theorem extraPosition_case : ProgramCorrect extraPositionTS extraPositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair extraPositionTS extraPositionJS).map (fun f =>
    let xs := [97,98]
    (f.returned xs, f.other xs, f.wanted xs)) = some (0,some (0),true) := by
  decide +kernel

private theorem orderPosition_case : ProgramCorrect orderPositionTS orderPositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair orderPositionTS orderPositionJS).map (fun f =>
    let xs := [97,98]
    (f.returned xs, f.other xs, f.wanted xs)) = some (0,some (0),true) := by
  decide +kernel

example : ∃ f, readPair orderPositionFaultTS orderPositionFaultJS = some f ∧
    ShortestFailure orderPositionFaultTS orderPositionFaultJS f [97,98] := by
  exact failure_pair (by decide +kernel)

example : (readPair orderPositionFaultTS orderPositionFaultJS).map (fun f =>
    let xs := [97,98]
    (f.returned xs, f.other xs, f.wanted xs)) = some (0,some (1),true) := by
  decide +kernel

example : ∃ f, readPair behindPositionFaultTS behindPositionFaultJS = some f ∧
    ShortestFailure behindPositionFaultTS behindPositionFaultJS f [97,98] := by
  exact failure_pair (by decide +kernel)

example : (readPair behindPositionFaultTS behindPositionFaultJS).map (fun f =>
    let xs := [97,98]
    (f.returned xs, f.other xs, f.wanted xs)) = some (1,some (0),true) := by
  decide +kernel

example : ∃ f, readPair onlyPositionFaultTS onlyPositionFaultJS = some f ∧
    ShortestFailure onlyPositionFaultTS onlyPositionFaultJS f [97] := by
  exact failure_pair (by decide +kernel)

example : (readPair onlyPositionFaultTS onlyPositionFaultJS).map (fun f =>
    let xs := [97]
    (f.returned xs, f.other xs, f.wanted xs)) = some (-1,some (0),true) := by
  decide +kernel

example : ∃ f, readPair multilinePositionFaultTS multilinePositionFaultJS = some f ∧
    ShortestFailure multilinePositionFaultTS multilinePositionFaultJS f [0,97] := by
  exact failure_pair (by decide +kernel)

example : (readPair multilinePositionFaultTS multilinePositionFaultJS).map (fun f =>
    let xs := [0,97]
    (f.returned xs, f.other xs, f.wanted xs)) = some (-1,some (1),true) := by
  decide +kernel

private theorem unequalPosition_case : ProgramCorrect unequalPositionTS unequalPositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair unequalPositionTS unequalPositionJS).map (fun f =>
    let xs := []
    (f.returned xs, f.other xs, f.wanted xs)) = some (0,some (-1),false) := by
  decide +kernel

-- A change of mode between the two expressions requires a separate
-- cursor model. Reject it, as well as malformed and unparenthesized
-- fallbacks, before invoking the equivalence decision.
private def moduleJS (rhs : String) : Codes := letters
  ("export function f(s){return /a/.exec(s)?.index ?? -1;}\n" ++
   "function f_ensures(t,n){return n === " ++ rhs ++ ";}")

example : ["(t.match(/a/u)?.index ?? -1)", "(/a/m.exec(t)?.index ?? -1)",
    "/a/.exec(t)?.index ?? -1", "(t.match(/a/)?.index ?? 0)",
    "(s.match(/a/)?.index ?? -1)", "(/a/g.exec(t)?.index ?? -1)",
    "(/a/.exec(t).index ?? -1)"
  ].all (fun raw => (readJS (moduleJS raw)).isNone) = true := by decide +kernel

example : (readJS (moduleJS "(t.match(/a/s)?.index ?? -1)")).isSome = true := by
  decide +kernel

end ECMA.RegExp.Position
