import ObjectAssignSpecRead

namespace ECMA.Objects.Assign.Spec.ReadTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def ts := letters "interface Cell {
    x: bigint;
    y: bigint;
}

export function merge(dst: Cell, left: Cell, right: Cell): Cell {
    return Object.assign(dst, left, right, dst);
}
"
private def js := letters "export function merge(dst, left, right) {
    return Object.assign(dst, left, right, dst);
}
"

private def source := ts ++ letters "
function merge_ensures(dst: Cell, left: Cell, right: Cell, result: Cell): boolean {
    return result === dst && (right === dst
        ? result.x === left.x && result.y === left.y
        : result.x === right.x && result.y === right.y);
}
"
private def emitted := js ++ letters "function merge_ensures(dst, left, right, result) {
    return result === dst && (right === dst
        ? result.x === left.x && result.y === left.y
        : result.x === right.x && result.y === right.y);
}
"

private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private def file := (readPair source emitted).get accepted
private theorem pair : Corresponds source emitted file :=
  readPair_iff.mp (Option.some_get accepted).symm
private theorem checked : file.verify = true := by rfl'
example : ProgramCorrect source emitted := pair.correct checked

private def badSource := ts ++ letters "
function merge_ensures(dst: Cell, left: Cell, right: Cell, result: Cell): boolean {
    return result === dst && (right === dst
        ? (left === dst ? result.y === left.y : result.y === left.x)
        : result.y === right.y);
}
"
private def badEmitted := js ++ letters "function merge_ensures(dst, left, right, result) {
    return result === dst && (right === dst
        ? (left === dst ? result.y === left.y : result.y === left.x)
        : result.y === right.y);
}
"

private theorem supported : (readPair badSource badEmitted).isSome = true := by rfl'
private def fault := (readPair badSource badEmitted).get supported
private theorem matched : Corresponds badSource badEmitted fault :=
  readPair_iff.mp (Option.some_get supported).symm
private def witness : Observation := ⟨0, 1, 0, 0, (0, 1), (2, 3), (0, 1), (2, 3)⟩
private theorem failed : fault.counterexample = some witness := by rfl'
example : ¬ProgramCorrect badSource badEmitted := matched.refuted failed
example : Counterexample badSource badEmitted fault witness := matched.exposes failed

private def operands : List Operand := [.param .src, .param .other, .param .dst]
example : file.sources = operands := by rfl'

-- A late copy from the target itself preserves prior writes.
example (a b : Ref) (different : b ≠ a) :
    Args.last ⟨a, b, a⟩ operands = .src := by
  simp [Args.last, operands, Args.external, Args.ref, different]
example (a b c : Ref) (different : c ≠ a) :
    Args.last ⟨a, b, c⟩ operands = .other := by
  by_cases eq : b = a <;> simp [Args.last, operands, Args.external, Args.ref, eq, different]
example (a : Ref) : Args.last ⟨a, a, a⟩ operands = .dst := by
  simp [Args.last, operands, Args.external, Args.ref]

private def twoTS := letters "interface Cell { x: bigint; y: bigint; }
export function copy(out: Cell, input: Cell): Cell {
    return Object.assign(out, null, input, undefined, out);
}
function copy_ensures(out: Cell, input: Cell, result: Cell): boolean {
    return out === result && input.x === result.x && input.y === out.y;
}"
private def twoJS := letters "export function copy(out, input) {
    return Object.assign(out, null, input, undefined, out);
}
function copy_ensures(out, input, result) {
    return out === result && input.x === result.x && input.y === out.y;
}"
example : ProgramCorrect twoTS twoJS := program_iff.mp (by rfl')

private def predicate (expr : String) := readJS (js ++ letters
  ("function merge_ensures(dst,left,right,result){return " ++ expr ++ ";}"))

example : (predicate "left !== dst || left.y === result.y").any File.verify = true := by rfl'
example : (predicate "result === left || result === right").any File.verify = false := by rfl'
example : (predicate "result.x === left.y").any File.verify = false := by rfl'
example : predicate "result.x == left.x" = none := by rfl'
example : predicate "result.x !== left.x" = none := by rfl'
example : predicate "result.x === left.x ? result === dst : left === dst" = none := by rfl'
example : predicate "result.z === left.z" = none := by rfl'
example : predicate "result.x === input.x" = none := by rfl'
example : predicate "result === dst;return false" = none := by rfl'
example : predicate "\nresult === dst" = none := by rfl'
example : predicate "\rresult === dst" = none := by rfl'
example : predicate "\r\nresult === dst" = none := by rfl'
example : readJS (js ++ letters
    "function merge_ensures(dst,right,left,result){return result === dst;}") = none := by rfl'
example : readTS (ts ++ letters "function merge_ensures(dst:Cell,left:Cell,right:Cell,
    result:bigint):boolean{return result === dst;}") = none := by rfl'
example : readPair source badEmitted = none := by rfl'
example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS js = none := by rfl'

end ECMA.Objects.Assign.Spec.ReadTests
