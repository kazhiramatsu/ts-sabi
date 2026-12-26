import ObjectLocalRead

namespace ECMA.Objects.Locals.ReadTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

-- Existing syntax probes, paired with actual esnext output.
private def assignTS := letters "export function use(x: bigint): bigint {
    return Object.assign({ value: 0n }, { value: x }).value;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x; }
"
private def assignJS := letters "export function use(x) {
    return Object.assign({ value: 0n }, { value: x }).value;
}
function use_ensures(x, result) { return result === x; }
"
example : ProgramCorrect assignTS assignJS := program_iff.mp (by rfl')

private def proxyTS := letters "export function use(x: bigint): bigint {
    return new Proxy({ value: x }, { get: (t) => t.value + 1n }).value;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x + 1n; }
"
private def proxyJS := letters "export function use(x) {
    return new Proxy({ value: x }, { get: (t) => t.value + 1n }).value;
}
function use_ensures(x, result) { return result === x + 1n; }
"
example : ProgramCorrect proxyTS proxyJS := program_iff.mp (by rfl')

private def prototypeTS := letters "export function use(x: bigint): bigint {
    const o = { value: x };
    Object.setPrototypeOf(o, null);
    return o.value;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x; }
"
private def prototypeJS := letters "export function use(x) {
    const o = { value: x };
    Object.setPrototypeOf(o, null);
    return o.value;
}
function use_ensures(x, result) { return result === x; }
"
example : ProgramCorrect prototypeTS prototypeJS := program_iff.mp (by rfl')

private def accessorTS := letters "class Box {
    #x = 0n;
    get value(): bigint { return this.#x; }
    set value(v: bigint) { this.#x = v + 1n; }
}
export function use(x: bigint): bigint {
    const b = new Box();
    b.value = x;
    return b.value;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x + 1n; }
"
private def accessorJS := letters "class Box {
    #x = 0n;
    get value() { return this.#x; }
    set value(v) { this.#x = v + 1n; }
}
export function use(x) {
    const b = new Box();
    b.value = x;
    return b.value;
}
function use_ensures(x, result) { return result === x + 1n; }
"
example : ProgramCorrect accessorTS accessorJS := program_iff.mp (by rfl')

private def inheritanceTS := letters "class Base {
    value(): bigint { return 1n; }
}
class Derived extends Base {
    #delta = 2n;
    override value(): bigint { return super.value() + this.#delta; }
}
export function use(): bigint { return new Derived().value(); }
function use_ensures(result: bigint): boolean { return result === 3n; }
"
private def inheritanceJS := letters "class Base {
    value() { return 1n; }
}
class Derived extends Base {
    #delta = 2n;
    value() { return super.value() + this.#delta; }
}
export function use() { return new Derived().value(); }
function use_ensures(result) { return result === 3n; }
"
example : ProgramCorrect inheritanceTS inheritanceJS := program_iff.mp (by rfl')

private def badTS := letters "export function increase(x: bigint): bigint {
    return new Proxy({ value: x }, { get: (t) => t.value + 1n }).value;
}
function increase_ensures(x: bigint, result: bigint): boolean {
    return result <= 12n;
}
"
private def badJS := letters "export function increase(x) {
    return new Proxy({ value: x }, { get: (t) => t.value + 1n }).value;
}
function increase_ensures(x, result) {
    return result <= 12n;
}
"
private theorem supported : (readPair badTS badJS).isSome = true := by rfl'
private def fault := (readPair badTS badJS).get supported
private theorem matched : Corresponds badTS badJS fault :=
  readPair_iff.mp (Option.some_get supported).symm
private def witness : Observation := ⟨12, 13⟩
private theorem failed : fault.counterexample = some witness := by rfl'
example : ¬ProgramCorrect badTS badJS := matched.refuted failed
example : Counterexample badTS badJS fault witness := matched.exposes failed

private def adjust : Accessor :=
  ⟨letters "Box", letters "x", -3, letters "v", .sub (.scale 3 .input) (.lit 2),
    letters "box", .add .input (.lit 1)⟩
private def score : Derived :=
  ⟨letters "Base", letters "Derived", letters "delta", 3, .scale 2 .input, .sub,
    .argument (letters "a") (letters "v") (.add .input (.lit 2))⟩

example (s : Heap) (x : Int) : adjust.invoke x s =
    some ⟨adjust.final x s, .ok (.big (3 * x + 1)), adjust.events x⟩ := by
  rw [Accessor.executed]
  have eq : adjust.expected x = 3 * x + 1 := by
    change 3 * (x + 1) - 2 = _
    omega
  rw [eq]

example (s : Heap) (x : Int) : score.invoke x s =
    some ⟨score.ready s, .ok (.big (2 * x + 1)), score.events x⟩ := by
  rw [Derived.executed]
  have eq : score.expected x = 2 * x + 1 := by
    change 2 * (x + 2) - 3 = _
    omega
  rw [eq]

private def parsed (code : String) (post := "result === x") := readJS (letters
  ("export function use(x){" ++ code ++ "}function use_ensures(x,result){return " ++ post ++ ";}"))

example : (parsed "return {value:x}.value;").any File.verify = true := by rfl'
example : (parsed "const obj={value:x};return obj.value;").any File.verify = true := by rfl'
example : (parsed "return Object.assign({},{value:x}).value;").any File.verify = true := by rfl'
example : (parsed "return Object.setPrototypeOf({},{value:x}).value;").any File.verify =
    true := by rfl'
example : (parsed "return Object.setPrototypeOf({value:x},{value:1n}).value;").any File.verify =
    true := by rfl'
example : (parsed "return new Proxy({value:2n*x},{get:t=>t.value-x}).value;").any File.verify =
    true := by rfl'
example : (parsed "return ({value:x+1n}).value;" "result > x && x + 2n >= result").any
    File.verify = true := by rfl'
example : (parsed "return {value:-x}.value;" "result <= 7n").bind File.counterexample =
    some ⟨-8, 8⟩ := by rfl'
example : parsed "return Object.setPrototypeOf({},null).value;" = none := by rfl'
example : parsed "return Object.assign({value:x},{}).value;" = none := by rfl'
example : parsed "return Object.assign({value:x},{value:1n}).x;" = none := by rfl'
example : parsed "return new Proxy({value:x},{get:(x)=>x.value}).value;" = none := by rfl'
example : parsed "return new Proxy({value:x},{get:(t)=>this.value}).value;" = none := by rfl'
example : parsed "return new Proxy({value:x},{get:(t)\n=>t.value}).value;" = none := by rfl'
example : parsed "return new Proxy({value:x},{get:(t) = > t.value}).value;" = none := by rfl'
example : parsed "const x={value:x};return x.value;" = none := by rfl'
example : parsed "return {value:x*x}.value;" = none := by rfl'
example : parsed "return {value:x}.value;" "result < = x" = none := by rfl'
example : parsed "return\n{value:x}.value;" = none := by rfl'
example : parsed "return\r{value:x}.value;" = none := by rfl'
example : parsed "return\r\n{value:x}.value;" = none := by rfl'
example : readPair inheritanceTS accessorJS = none := by rfl'
example : readPair assignTS prototypeJS = none := by rfl'
example : readJS proxyTS = none := by rfl'
example : readTS proxyJS = none := by rfl'
example : readJS (assignJS ++ letters "export function hidden(){}") = none := by rfl'

private def box (slot : String) (setter := "v") (field := "#x") := readJS (letters
  ("class Box{" ++ field ++ "=0n;get value(){return this." ++ slot ++ ";}
    set value(v){this.#x=" ++ setter ++ ";}}
    export function use(x){const b=new Box();b.value=x;return b.value;}
    function use_ensures(x,result){return result===x;}"))

example : (box "#x").any File.verify = true := by rfl'
example : box "# x" = none := by rfl'
example : box "#y" = none := by rfl'
example : box "#x" "x" = none := by rfl'
example : box "#x" "v" "# x" = none := by rfl'

end ECMA.Objects.Locals.ReadTests
