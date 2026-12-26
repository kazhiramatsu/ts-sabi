import ObjectReceiverRead

namespace ECMA.Objects.Receiver.ReadTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def tsDefault := letters "interface Outcome {
    value: bigint | undefined;
    target: bigint;
    same: boolean;
    owns: boolean;
}

class Vault {
    #value: bigint;
    constructor(v: bigint) { this.#value = v - 4n; }
    get value(): bigint { return this.#value; }
    owns(other: object): boolean { return #value in other; }
}

export function peek(x: bigint, through: boolean): Outcome {
    const target = new Vault(x);
    const proxy = new Proxy(target, {});
    let value: bigint | undefined;
    try { value = proxy.value; } catch { value = undefined; }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}

function peek_ensures(x: bigint, through: boolean, result: Outcome): boolean {
    return result.target === x - 4n && result.same && !result.owns &&
        (through ? result.value === undefined : result.value === undefined);
}
"
private def jsDefault := letters "class Vault {
    #value;
    constructor(v) { this.#value = v - 4n; }
    get value() { return this.#value; }
    owns(other) { return #value in other; }
}
export function peek(x, through) {
    const target = new Vault(x);
    const proxy = new Proxy(target, {});
    let value;
    try {
        value = proxy.value;
    }
    catch {
        value = undefined;
    }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}
function peek_ensures(x, through, result) {
    return result.target === x - 4n && result.same && !result.owns &&
        (through ? result.value === undefined : result.value === undefined);
}
"

private def tsFault := letters "interface Outcome {
    value: bigint | undefined;
    target: bigint;
    same: boolean;
    owns: boolean;
}

class Vault {
    #value: bigint;
    constructor(v: bigint) { this.#value = v + 1n; }
    get value(): bigint { return this.#value; }
    owns(other: object): boolean { return #value in other; }
}

export function peek(x: bigint, through: boolean): Outcome {
    const target = new Vault(x);
    const proxy = new Proxy(target, {});
    let value: bigint | undefined;
    try { value = proxy.value; } catch { value = undefined; }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}

function peek_ensures(x: bigint, through: boolean, result: Outcome): boolean {
    return result.target === x + 1n && result.same && !result.owns &&
        (through ? result.value === undefined : result.value === x + 1n);
}
"
private def jsFault := letters "class Vault {
    #value;
    constructor(v) { this.#value = v + 1n; }
    get value() { return this.#value; }
    owns(other) { return #value in other; }
}
export function peek(x, through) {
    const target = new Vault(x);
    const proxy = new Proxy(target, {});
    let value;
    try {
        value = proxy.value;
    }
    catch {
        value = undefined;
    }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}
function peek_ensures(x, through, result) {
    return result.target === x + 1n && result.same && !result.owns &&
        (through ? result.value === undefined : result.value === x + 1n);
}
"

private def tsHidden := letters "interface Outcome {
    value: bigint | undefined;
    target: bigint;
    same: boolean;
    owns: boolean;
}

class Vault {
    #value: bigint;
    constructor(v: bigint) { this.#value = 2n * v + 3n; }
    get value(): bigint { return this.#value; }
    owns(other: object): boolean { return #value in other; }
}

export function peek(x: bigint, through: boolean): Outcome {
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        get(t, key, receiver) { return Reflect.get(t, key); },
        getPrototypeOf(t) { return null; }
    });
    let value: bigint | undefined;
    try { value = proxy.value; } catch { value = undefined; }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}

function peek_ensures(x: bigint, through: boolean, result: Outcome): boolean {
    return result.target === 2n * x + 3n && !result.same && !result.owns &&
        (through ? result.value === 2n * x + 3n : result.value === 2n * x + 3n);
}
"
private def jsHidden := letters "class Vault {
    #value;
    constructor(v) { this.#value = 2n * v + 3n; }
    get value() { return this.#value; }
    owns(other) { return #value in other; }
}
export function peek(x, through) {
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        get(t, key, receiver) { return Reflect.get(t, key); },
        getPrototypeOf(t) { return null; }
    });
    let value;
    try {
        value = proxy.value;
    }
    catch {
        value = undefined;
    }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}
function peek_ensures(x, through, result) {
    return result.target === 2n * x + 3n && !result.same && !result.owns &&
        (through ? result.value === 2n * x + 3n : result.value === 2n * x + 3n);
}
"

private def tsSpec := letters "interface Outcome {
    value: bigint | undefined;
    target: bigint;
    same: boolean;
    owns: boolean;
}

class Vault {
    #value: bigint;
    constructor(v: bigint) { this.#value = v + 1n; }
    get value(): bigint { return this.#value; }
    owns(other: object): boolean { return #value in other; }
}

export function peek(x: bigint, through: boolean): Outcome {
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        get(t, key, receiver) { return Reflect.get(t, key, through ? receiver : t); }
    });
    let value: bigint | undefined;
    try { value = proxy.value; } catch { value = undefined; }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}

function peek_ensures(x: bigint, through: boolean, result: Outcome): boolean {
    return result.target === x + 1n && result.same && !result.owns &&
        (through ? result.value === undefined : result.value === x + 1n);
}
"
private def jsSpec := letters "class Vault {
    #value;
    constructor(v) { this.#value = v + 1n; }
    get value() { return this.#value; }
    owns(other) { return #value in other; }
}
export function peek(x, through) {
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        get(t, key, receiver) { return Reflect.get(t, key, through ? receiver : t); }
    });
    let value;
    try {
        value = proxy.value;
    }
    catch {
        value = undefined;
    }
    return { value, target: target.value, same: proxy instanceof Vault, owns: target.owns(proxy) };
}
function peek_ensures(x, through, result) {
    return result.target === x + 1n && result.same && !result.owns &&
        (through ? result.value === undefined : result.value === x + 1n);
}
"

example : ProgramCorrect tsSpec jsSpec := program_iff.mp (by rfl')
example : ProgramCorrect tsDefault jsDefault := program_iff.mp (by rfl')
example : ProgramCorrect tsHidden jsHidden := program_iff.mp (by rfl')

private def bad : File := ⟨
  ⟨letters "peek", letters "x", letters "Vault", letters "value", letters "v",
    .add .input (.lit 1), .input, .missing, .missing⟩,
  ⟨.add .input (.lit 1), true, false, none, some (.add .input (.lit 1))⟩⟩
private def violation : Observation := ⟨0, false, none, 1, true, false⟩
private theorem wrong : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')
example : Counterexample tsFault jsFault bad violation := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFault jsFault := wrong.refuted (o := violation) (by rfl')

example : readTS jsSpec = none := by decide +kernel
example : readJS tsSpec = none := by decide +kernel
example : readPair tsSpec jsFault = none := by decide +kernel
example : readPair tsFault jsSpec = none := by decide +kernel
example : readJS (jsDefault ++ letters "export function extra(){}") = none := by decide +kernel

private def short (choice := "through?receiver:t") (extra := "") (rhs := "proxy.value")
    (brand := "target.owns(proxy)") (receiver := "receiver") (ret := "return ")
    (recovery := "undefined") (same := "proxy instanceof Vault")
    (field := "#value") (expected := "x+1n") : List Nat :=
  letters "class Vault{" ++ letters field ++
  letters ";constructor(v){this.#value=v+1n;}get value(){return this.#value;}owns(other){return #value in other;}}
  export function peek(x,through){const target=new Vault(x);const proxy=new Proxy(target,
  {get(t,key," ++ letters receiver ++ letters "){" ++ letters ret ++
  letters "Reflect.get(t,key," ++ letters choice ++ letters ");}" ++ letters extra ++
  letters "});let value;try{value=" ++ letters rhs ++ letters ";}catch{value=" ++ letters recovery ++
  letters ";}return {value,target:target.value,same:" ++ letters same ++ letters ",owns:" ++
  letters brand ++ letters "};}
  function peek_ensures(x,through,result){return result.target===x+1n&&result.same&&!result.owns&&
    (through?result.value===undefined:result.value===" ++ letters expected ++ letters ");}"

example : check tsSpec (short (choice := "through?receiver:t")) = true := by decide +kernel
example : readPair tsSpec (short (choice := "through?t:receiver")) = none := by decide +kernel
example : (readJS (short (choice := "t"))).bind File.counterexample =
    some ⟨0, true, some 1, 1, true, false⟩ := by decide +kernel
example : (readJS (short (choice := "receiver"))).bind File.counterexample =
    some violation := by decide +kernel
example : (readJS (short (expected := "x+x+1n"))).bind File.counterexample =
    some ⟨1, false, some 2, 2, true, false⟩ := by decide +kernel
example : (readJS (short (extra := ",getPrototypeOf(t){return Reflect.getPrototypeOf(t);}"))).any
    File.verify = true := by decide +kernel
example : (readJS (short (extra := ",getPrototypeOf(t){return null;}"))).bind File.counterexample =
    some ⟨0, false, some 1, 1, false, false⟩ := by decide +kernel

example : [
  short (choice := "other"), short (choice := "through?t:undefined"),
  short (choice := "through?receiver:target"), short (receiver := "t"),
  short (field := "#v"), short (field := "# value"), short (field := "#value:bigint"),
  short (ret := "return\n"), short (ret := "return\r"), short (ret := "return\r\n")
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel
example : [
  short (rhs := "target.value"), short (recovery := "0n"),
  short (brand := "target.owns(target)"), short (brand := "proxy.owns(proxy)"),
  short (same := "target instanceof Vault"), short (same := "proxy instanceof Object"),
  short (extra := ",getPrototypeOf(t){return undefined;}"),
  short (extra := ",getPrototypeOf(t){Object.freeze(t);return null;}")
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel

-- [[GetPrototypeOf]] checks extensibility after the trap ran. A trap
-- which closes the target and lies about its parent must fail.
private def locked (s : Heap) : Heap := put s 7 {s 7 with extensible := false}

private def close : Hooks :=
  fun _ _ _ s => some ⟨locked s, .ok (.prim .null), []⟩

example (s : Heap) (v : Int) :
    let t := world s v none .hidden
    proxy.getPrototypeOf (Proxy.ordinary close (· == 11) 2) t =
      some ⟨locked t, .error (.error .typeError), [.call 11 (.ref 8) [target]]⟩ := by rfl'

example (o : Obj) : Proxy.prototypeResult o .undef = .error (.error .typeError) := rfl
example (o : Obj) : Proxy.prototypeResult o (.big 0) = .error (.error .typeError) := rfl
example (s : Heap) :
    Proxy.revoked.getPrototypeOf (dispatch none .missing) s =
      some ⟨s, .error (.error .typeError), []⟩ := rfl

end ECMA.Objects.Receiver.ReadTests
