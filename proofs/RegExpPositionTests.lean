import RegExpPositionExact

namespace ECMA.RegExp.Position
open JSText Index

open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

private def capturePositionTS := letters "export function capturePosition(text: string): number {
    return /(?<tag>ab)c/.exec(text)?.index ?? -1;
}

function capturePosition_ensures(input: string, result: number): boolean {
    return (result >= 0) === /abc/.test(input);
}
"
private def capturePositionJS := letters "export function capturePosition(text) {
    return /(?<tag>ab)c/.exec(text)?.index ?? -1;
}
function capturePosition_ensures(input, result) {
    return (result >= 0) === /abc/.test(input);
}
"

private def startPositionTS := letters "export function startPosition(text: string): number {
    return text.match(/(?<token>a)b/m)?.index ?? -1;
}

function startPosition_ensures(input: string, result: number): boolean {
    return (result === 0) === /^ab/.test(input);
}
"
private def startPositionJS := letters "export function startPosition(text) {
    return text.match(/(?<token>a)b/m)?.index ?? -1;
}
function startPosition_ensures(input, result) {
    return (result === 0) === /^ab/.test(input);
}
"

private def negativePositionTS := letters "export function negativePosition(text: string): number {
    return /(?<digits>[0-9]+)/.exec(text)?.index ?? -1;
}

function negativePosition_ensures(input: string, result: number): boolean {
    return (result === -1) === !/\\d/.test(input);
}
"
private def negativePositionJS := letters "export function negativePosition(text) {
    return /(?<digits>[0-9]+)/.exec(text)?.index ?? -1;
}
function negativePosition_ensures(input, result) {
    return (result === -1) === !/\\d/.test(input);
}
"

private def emptyPositionTS := letters "export function emptyPosition(text: string): number {
    return /(?<marker>)/.exec(text)?.index ?? -1;
}

function emptyPosition_ensures(input: string, result: number): boolean {
    return (result === 0) === /(?:)/.test(input);
}
"
private def emptyPositionJS := letters "export function emptyPosition(text) {
    return /(?<marker>)/.exec(text)?.index ?? -1;
}
function emptyPosition_ensures(input, result) {
    return (result === 0) === /(?:)/.test(input);
}
"

private def positionFaultTS := letters "export function positionFault(text: string): number {
    return /(?<word>ab)c/.exec(text)?.index ?? -1;
}

function positionFault_ensures(input: string, result: number): boolean {
    return (result >= 0) === /ab/.test(input);
}
"
private def positionFaultJS := letters "export function positionFault(text) {
    return /(?<word>ab)c/.exec(text)?.index ?? -1;
}
function positionFault_ensures(input, result) {
    return (result >= 0) === /ab/.test(input);
}
"

private def startPositionFaultTS := letters "export function startPositionFault(text: string): number {
    return text.match(/(?<line>a)/m)?.index ?? -1;
}

function startPositionFault_ensures(input: string, result: number): boolean {
    return (result === 0) === /^a/m.test(input);
}
"
private def startPositionFaultJS := letters "export function startPositionFault(text) {
    return text.match(/(?<line>a)/m)?.index ?? -1;
}
function startPositionFault_ensures(input, result) {
    return (result === 0) === /^a/m.test(input);
}
"

private theorem capturePosition_case : ProgramCorrect capturePositionTS capturePositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair capturePositionTS capturePositionJS).map (fun f =>
    let xs := [120,97,98,99]
    (f.returned xs, f.actual xs, f.wanted xs)) = some (1,true,true) := by
  decide +kernel

private theorem startPosition_case : ProgramCorrect startPositionTS startPositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair startPositionTS startPositionJS).map (fun f =>
    let xs := [10,97,98]
    (f.returned xs, f.actual xs, f.wanted xs)) = some (1,false,false) := by
  decide +kernel

private theorem negativePosition_case : ProgramCorrect negativePositionTS negativePositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair negativePositionTS negativePositionJS).map (fun f =>
    let xs := [120,49,50]
    (f.returned xs, f.actual xs, f.wanted xs)) = some (1,true,true) := by
  decide +kernel

private theorem emptyPosition_case : ProgramCorrect emptyPositionTS emptyPositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair emptyPositionTS emptyPositionJS).map (fun f =>
    let xs := []
    (f.returned xs, f.actual xs, f.wanted xs)) = some (0,true,true) := by
  decide +kernel

example : ∃ f, readPair positionFaultTS positionFaultJS = some f ∧
    ShortestFailure positionFaultTS positionFaultJS f [97,98] := by
  exact failure_pair (by decide +kernel)

example : (readPair positionFaultTS positionFaultJS).map (fun f =>
    let xs := [97,98]
    (f.returned xs, f.actual xs, f.wanted xs)) = some (-1,false,true) := by
  decide +kernel

example : ∃ f, readPair startPositionFaultTS startPositionFaultJS = some f ∧
    ShortestFailure startPositionFaultTS startPositionFaultJS f [10,97] := by
  exact failure_pair (by decide +kernel)

example : (readPair startPositionFaultTS startPositionFaultJS).map (fun f =>
    let xs := [10,97]
    (f.returned xs, f.actual xs, f.wanted xs)) = some (1,false,true) := by
  decide +kernel

end ECMA.RegExp.Position
