import RegExpPositionExact

namespace ECMA.RegExp.Position
open JSText Index

open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

private def astralPositionTS := letters "export function astralPosition(text: string): number {
    return text.match(/(?<=😀)(?<next>x)/u)?.index ?? -1;
}

function astralPosition_ensures(input: string, result: number): boolean {
    return (result !== -1) === /😀x/u.test(input);
}
"
private def astralPositionJS := letters "export function astralPosition(text) {
    return text.match(/(?<=😀)(?<next>x)/u)?.index ?? -1;
}
function astralPosition_ensures(input, result) {
    return (result !== -1) === /😀x/u.test(input);
}
"

private def astralPositionFaultTS := letters "export function astralPositionFault(text: string): number {
    return /(?<=😀)x/u.exec(text)?.index ?? -1;
}

function astralPositionFault_ensures(input: string, result: number): boolean {
    return (result >= 0) === /[]/.test(input);
}
"
private def astralPositionFaultJS := letters "export function astralPositionFault(text) {
    return /(?<=😀)x/u.exec(text)?.index ?? -1;
}
function astralPositionFault_ensures(input, result) {
    return (result >= 0) === /[]/.test(input);
}
"

private def surrogatePositionFaultTS := letters "export function surrogatePositionFault(text: string): number {
    return /(?<=\\uD800)x/u.exec(text)?.index ?? -1;
}

function surrogatePositionFault_ensures(input: string, result: number): boolean {
    return (result >= 0) === /[]/.test(input);
}
"
private def surrogatePositionFaultJS := letters "export function surrogatePositionFault(text) {
    return /(?<=\\uD800)x/u.exec(text)?.index ?? -1;
}
function surrogatePositionFault_ensures(input, result) {
    return (result >= 0) === /[]/.test(input);
}
"

private theorem astralPosition_case : ProgramCorrect astralPositionTS astralPositionJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example : (readPair astralPositionTS astralPositionJS).map (fun f =>
    let xs := [55357,56832,120]
    (f.returned xs, f.actual xs, f.wanted xs)) = some (2,true,true) := by
  decide +kernel

example : ∃ f, readPair astralPositionFaultTS astralPositionFaultJS = some f ∧
    ShortestFailure astralPositionFaultTS astralPositionFaultJS f [55357,56832,120] := by
  exact failure_pair (by decide +kernel)

example : (readPair astralPositionFaultTS astralPositionFaultJS).map (fun f =>
    let xs := [55357,56832,120]
    (f.returned xs, f.actual xs, f.wanted xs)) = some (2,true,false) := by
  decide +kernel

example : ∃ f, readPair surrogatePositionFaultTS surrogatePositionFaultJS = some f ∧
    ShortestFailure surrogatePositionFaultTS surrogatePositionFaultJS f [55296,120] := by
  exact failure_pair (by decide +kernel)

example : (readPair surrogatePositionFaultTS surrogatePositionFaultJS).map (fun f =>
    let xs := [55296,120]
    (f.returned xs, f.actual xs, f.wanted xs)) = some (1,true,false) := by
  decide +kernel

end ECMA.RegExp.Position
