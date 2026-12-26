import ObjectFactoryRead

namespace ECMA.Objects.Factory.ReadTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def tsFault := letters "interface Cell {
    readonly value: bigint;
    same(other: object): boolean;
    owns(other: object): boolean;
}

class Local {
    #value: bigint;
    constructor(v: bigint) { this.#value = v + 1n; }
    get value(): bigint { return this.#value; }
    same(other: object): boolean { return other instanceof Local; }
    owns(other: object): boolean { return #value in other; }
}

export function make(x: bigint): Cell {
    return new Local(x);
}

function make_ensures(x: bigint, result: Cell, earlier: Cell | undefined): boolean {
    return result.value === x + 1n && result.same(result) && result.owns(result) &&
        (earlier === undefined || (
            !result.same(earlier) && !result.owns(earlier) &&
            !earlier.same(result) && !earlier.owns(result)));
}
"
private def jsFault := letters "class Local {
    #value;
    constructor(v) { this.#value = v + 1n; }
    get value() { return this.#value; }
    same(other) { return other instanceof Local; }
    owns(other) { return #value in other; }
}
export function make(x) {
    return new Local(x);
}
function make_ensures(x, result, earlier) {
    return result.value === x + 1n && result.same(result) && result.owns(result) &&
        (earlier === undefined || (!result.same(earlier) && !result.owns(earlier) &&
            !earlier.same(result) && !earlier.owns(result)));
}
"

private def tsLocal := letters "interface Cell {
    readonly value: bigint;
    same(other: object): boolean;
    owns(other: object): boolean;
}

export function make(x: bigint): Cell {
    class Local {
        #value: bigint;
        constructor(v: bigint) { this.#value = 2n * v - 3n; }
        get value(): bigint { return this.#value; }
        same(other: object): boolean { return other instanceof Local; }
        owns(other: object): boolean { return #value in other; }
    }
    return new Local(x);
}

function make_ensures(x: bigint, result: Cell, earlier: Cell | undefined): boolean {
    return result.value === x + x - 3n && result.same(result) && result.owns(result) &&
        (earlier === undefined || (
            !result.same(earlier) && !result.owns(earlier) &&
            !earlier.same(result) && !earlier.owns(result)));
}
"
private def jsLocal := letters "export function make(x) {
    class Local {
        #value;
        constructor(v) { this.#value = 2n * v - 3n; }
        get value() { return this.#value; }
        same(other) { return other instanceof Local; }
        owns(other) { return #value in other; }
    }
    return new Local(x);
}
function make_ensures(x, result, earlier) {
    return result.value === x + x - 3n && result.same(result) && result.owns(result) &&
        (earlier === undefined || (!result.same(earlier) && !result.owns(earlier) &&
            !earlier.same(result) && !earlier.owns(result)));
}
"

private def tsShared := letters "interface Cell {
    readonly value: bigint;
    same(other: object): boolean;
    owns(other: object): boolean;
}

class Local {
    #value: bigint;
    constructor(v: bigint) { this.#value = 5n - v; }
    get value(): bigint { return this.#value; }
    same(other: object): boolean { return other instanceof Local; }
    owns(other: object): boolean { return #value in other; }
}

export function make(x: bigint): Cell {
    return new Local(x);
}

function make_ensures(x: bigint, result: Cell, earlier: Cell | undefined): boolean {
    return result.value === 5n - x && result.same(result) && result.owns(result) &&
        (earlier === undefined || (
            result.same(earlier) && result.owns(earlier) &&
            earlier.same(result) && earlier.owns(result)));
}
"
private def jsShared := letters "class Local {
    #value;
    constructor(v) { this.#value = 5n - v; }
    get value() { return this.#value; }
    same(other) { return other instanceof Local; }
    owns(other) { return #value in other; }
}
export function make(x) {
    return new Local(x);
}
function make_ensures(x, result, earlier) {
    return result.value === 5n - x && result.same(result) && result.owns(result) &&
        (earlier === undefined || (result.same(earlier) && result.owns(earlier) &&
            earlier.same(result) && earlier.owns(result)));
}
"

private def tsSpec := letters "interface Cell {
    readonly value: bigint;
    same(other: object): boolean;
    owns(other: object): boolean;
}

export function make(x: bigint): Cell {
    const Box = class Local {
        #value: bigint;
        constructor(v: bigint) { this.#value = v + 1n; }
        get value(): bigint { return this.#value; }
        same(other: object): boolean { return other instanceof Local; }
        owns(other: object): boolean { return #value in other; }
    };
    return new Box(x);
}

function make_ensures(x: bigint, result: Cell, earlier: Cell | undefined): boolean {
    return result.value === x + 1n && result.same(result) && result.owns(result) &&
        (earlier === undefined || (
            !result.same(earlier) && !result.owns(earlier) &&
            !earlier.same(result) && !earlier.owns(result)));
}
"
private def jsSpec := letters "export function make(x) {
    const Box = class Local {
        #value;
        constructor(v) { this.#value = v + 1n; }
        get value() { return this.#value; }
        same(other) { return other instanceof Local; }
        owns(other) { return #value in other; }
    };
    return new Box(x);
}
function make_ensures(x, result, earlier) {
    return result.value === x + 1n && result.same(result) && result.owns(result) &&
        (earlier === undefined || (!result.same(earlier) && !result.owns(earlier) &&
            !earlier.same(result) && !earlier.owns(result)));
}
"

example : ProgramCorrect tsSpec jsSpec := program_iff.mp (by rfl')
example : ProgramCorrect tsLocal jsLocal := program_iff.mp (by rfl')
example : ProgramCorrect tsShared jsShared := program_iff.mp (by rfl')

private def bad : File := ⟨
  ⟨letters "make", letters "x", .shared, letters "Local", letters "value", letters "v",
    .add .input (.lit 1), .input⟩,
  ⟨.add .input (.lit 1), false, false, false, false⟩⟩

private theorem mismatch : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')

private def violation : Observation := ⟨0,1,true,true,true,true,true⟩

example : Counterexample tsFault jsFault bad violation := mismatch.exposes (by rfl')
example : ¬ProgramCorrect tsFault jsFault := mismatch.refuted (o := violation) (by rfl')

example : readTS jsSpec = none := by decide +kernel
example : readJS tsSpec = none := by decide +kernel
example : readJS (jsShared ++ letters "export function extra(){}") = none := by decide +kernel

private def short (head := "const Box=class Local") (tail := ";") (alloc := "Box")
    (target := "Local") (field := "#value") (check := "#value")
    (ret := "return ") (read := "return this.#value;")
    (init := "v+1n") (arg := "x") (extra := "") : List Nat :=
  letters "export function make(x){" ++ letters head ++
  letters "{" ++ letters field ++ letters ";constructor(v){this.#value=" ++
  letters init ++ letters ";}get value(){" ++ letters read ++
  letters "}same(other){return other instanceof " ++ letters target ++
  letters ";}owns(other){return " ++ letters check ++
  letters " in other;}}" ++ letters tail ++ letters extra ++ letters ret ++ letters "new " ++
  letters alloc ++ letters "(" ++ letters arg ++
  letters ");}
  function make_ensures(x,result,earlier){return result.value===x+1n&&result.same(result)&&
  result.owns(result)&&(earlier===undefined||(!result.same(earlier)&&!result.owns(earlier)&&
  !earlier.same(result)&&!earlier.owns(result)));}"

example : check tsSpec (short (arg := "x")) = true := by decide +kernel
private def declaration := short (head := "class Local") (tail := "") (alloc := "Local")
example : (readJS declaration).any File.verify = true := by decide +kernel
-- Identical bodies and contract do not make a declaration an expression.
example : readPair tsSpec declaration = none := by decide +kernel
example : readPair tsSpec jsFault = none := by decide +kernel
example : readPair tsFault jsSpec = none := by decide +kernel
example : [
  (short (head := "const Box=()=>class Local")),
  (short (head := "const Box=()=>")),
  (short (head := "let Box=class Local")),
  (short (head := "const Box=class")),
  (short (head := "const Box=class other") (target := "other")),
  (short (head := "const x=class Local") (alloc := "x"))
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel
example : [
  (short (alloc := "Local")),
  (short (target := "Box")),
  (short (target := "other")),
  (short (field := "# value")),
  (short (field := "#value:bigint")),
  (short (check := "#other")),
  (short (check := "# value"))
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel
example : [
  (short (ret := "return\n")),
  (short (ret := "return\r")),
  (short (read := "return\r\nthis.#value;")),
  (short (init := "v*v")),
  (short (init := "x+1n")),
  (short (arg := "v")),
  (short (extra := "Object.freeze(Box);"))
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel
example : readPair tsSpec (short (init := "v+2n")) = none := by decide +kernel
example : readPair tsSpec (short (arg := "x+1n")) = none := by decide +kernel
example : (readJS (short (arg := "2n*x"))).bind File.counterexample =
    some ⟨1, 3, false, false, false, false, false⟩ := by decide +kernel

end ECMA.Objects.Factory.ReadTests
