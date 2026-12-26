import ObjectSetterRead

namespace ECMA.Objects.Setter.ReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

private def tsDefault := letters "interface Outcome {
    assigned: bigint | undefined;
    accepted: boolean | undefined;
    threw: boolean;
    value: bigint;
    attempts: bigint;
}

export function write(x: bigint, through: boolean, strict: boolean): Outcome {
    const audit = { value: 0n };
    class Vault {
        #value: bigint;
        constructor(v: bigint) { this.#value = v + 1n; }
        get value(): bigint { return this.#value; }
        set value(v: bigint) {
            audit.value += 1n;
            this.#value = v;
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, {});
    const next = x + 2n;
    let assigned: bigint | undefined;
    let accepted: boolean | undefined;
    let threw = false;
    try {
        if (strict) { assigned = proxy.value = next; }
        else { accepted = Reflect.set(proxy, \"value\", next); }
    } catch { threw = true; }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}

function write_ensures(x: bigint, through: boolean, strict: boolean, result: Outcome): boolean {
    return result.assigned === undefined &&
        result.accepted === undefined &&
        result.threw === true &&
        result.value === x + 1n &&
        result.attempts === 1n;
}
"
private def jsDefault := letters "export function write(x, through, strict) {
    const audit = { value: 0n };
    class Vault {
        #value;
        constructor(v) { this.#value = v + 1n; }
        get value() { return this.#value; }
        set value(v) {
            audit.value += 1n;
            this.#value = v;
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, {});
    const next = x + 2n;
    let assigned;
    let accepted;
    let threw = false;
    try {
        if (strict) {
            assigned = proxy.value = next;
        }
        else {
            accepted = Reflect.set(proxy, \"value\", next);
        }
    }
    catch {
        threw = true;
    }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}
function write_ensures(x, through, strict, result) {
    return result.assigned === undefined &&
        result.accepted === undefined &&
        result.threw === true &&
        result.value === x + 1n &&
        result.attempts === 1n;
}
"

private def tsFalse := letters "interface Outcome {
    assigned: bigint | undefined;
    accepted: boolean | undefined;
    threw: boolean;
    value: bigint;
    attempts: bigint;
}

export function write(x: bigint, through: boolean, strict: boolean): Outcome {
    const audit = { value: 0n };
    class Vault {
        #value: bigint;
        constructor(v: bigint) { this.#value = v + 1n; }
        get value(): bigint { return this.#value; }
        set value(v: bigint) {
            audit.value += 1n;
            this.#value = v;
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        set(t, key, v, receiver) {
            Reflect.set(t, key, v, through ? receiver : t);
            return false;
        }
    });
    const next = x + 2n;
    let assigned: bigint | undefined;
    let accepted: boolean | undefined;
    let threw = false;
    try {
        if (strict) { assigned = proxy.value = next; }
        else { accepted = Reflect.set(proxy, \"value\", next); }
    } catch { threw = true; }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}

function write_ensures(x: bigint, through: boolean, strict: boolean, result: Outcome): boolean {
    return result.assigned === undefined &&
        result.accepted === (through || strict ? undefined : false) &&
        result.threw === (through || strict) &&
        result.value === (through ? x + 1n : x + 2n) &&
        result.attempts === 1n;
}
"
private def jsFalse := letters "export function write(x, through, strict) {
    const audit = { value: 0n };
    class Vault {
        #value;
        constructor(v) { this.#value = v + 1n; }
        get value() { return this.#value; }
        set value(v) {
            audit.value += 1n;
            this.#value = v;
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        set(t, key, v, receiver) {
            Reflect.set(t, key, v, through ? receiver : t);
            return false;
        }
    });
    const next = x + 2n;
    let assigned;
    let accepted;
    let threw = false;
    try {
        if (strict) {
            assigned = proxy.value = next;
        }
        else {
            accepted = Reflect.set(proxy, \"value\", next);
        }
    }
    catch {
        threw = true;
    }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}
function write_ensures(x, through, strict, result) {
    return result.assigned === undefined &&
        result.accepted === (through || strict ? undefined : false) &&
        result.threw === (through || strict) &&
        result.value === (through ? x + 1n : x + 2n) &&
        result.attempts === 1n;
}
"

private def tsFault := letters "interface Outcome {
    assigned: bigint | undefined;
    accepted: boolean | undefined;
    threw: boolean;
    value: bigint;
    attempts: bigint;
}

export function write(x: bigint, through: boolean, strict: boolean): Outcome {
    const audit = { value: 0n };
    class Vault {
        #value: bigint;
        constructor(v: bigint) { this.#value = v + 1n; }
        get value(): bigint { return this.#value; }
        set value(v: bigint) {
            audit.value += 1n;
            this.#value = v;
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        set(t, key, v, receiver) {
            Reflect.set(t, key, v, through ? receiver : t);
            return false;
        }
    });
    const next = x + 2n;
    let assigned: bigint | undefined;
    let accepted: boolean | undefined;
    let threw = false;
    try {
        if (strict) { assigned = proxy.value = next; }
        else { accepted = Reflect.set(proxy, \"value\", next); }
    } catch { threw = true; }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}

function write_ensures(x: bigint, through: boolean, strict: boolean, result: Outcome): boolean {
    return result.assigned === undefined &&
        result.accepted === (through || strict ? undefined : false) &&
        result.threw === (through || strict) &&
        result.value === x + 1n &&
        result.attempts === 1n;
}
"
private def jsFault := letters "export function write(x, through, strict) {
    const audit = { value: 0n };
    class Vault {
        #value;
        constructor(v) { this.#value = v + 1n; }
        get value() { return this.#value; }
        set value(v) {
            audit.value += 1n;
            this.#value = v;
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        set(t, key, v, receiver) {
            Reflect.set(t, key, v, through ? receiver : t);
            return false;
        }
    });
    const next = x + 2n;
    let assigned;
    let accepted;
    let threw = false;
    try {
        if (strict) {
            assigned = proxy.value = next;
        }
        else {
            accepted = Reflect.set(proxy, \"value\", next);
        }
    }
    catch {
        threw = true;
    }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}
function write_ensures(x, through, strict, result) {
    return result.assigned === undefined &&
        result.accepted === (through || strict ? undefined : false) &&
        result.threw === (through || strict) &&
        result.value === x + 1n &&
        result.attempts === 1n;
}
"

private def tsSpec := letters "interface Outcome {
    assigned: bigint | undefined;
    accepted: boolean | undefined;
    threw: boolean;
    value: bigint;
    attempts: bigint;
}

export function write(x: bigint, through: boolean, strict: boolean): Outcome {
    const audit = { value: 0n };
    class Vault {
        #value: bigint;
        constructor(v: bigint) { this.#value = v + 1n; }
        get value(): bigint { return this.#value; }
        set value(v: bigint) {
            audit.value += 1n;
            this.#value = v + 3n;
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        set(t, key, v, receiver) {
            return Reflect.set(t, key, v, through ? receiver : t);
        }
    });
    const next = x + 2n;
    let assigned: bigint | undefined;
    let accepted: boolean | undefined;
    let threw = false;
    try {
        if (strict) { assigned = proxy.value = next; }
        else { accepted = Reflect.set(proxy, \"value\", next); }
    } catch { threw = true; }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}

function write_ensures(x: bigint, through: boolean, strict: boolean, result: Outcome): boolean {
    return result.assigned === (!through && strict ? x + 2n : undefined) &&
        result.accepted === (through || strict ? undefined : true) &&
        result.threw === through &&
        result.value === (through ? x + 1n : x + 5n) &&
        result.attempts === 1n;
}
"
private def jsSpec := letters "export function write(x, through, strict) {
    const audit = { value: 0n };
    class Vault {
        #value;
        constructor(v) { this.#value = v + 1n; }
        get value() { return this.#value; }
        set value(v) {
            audit.value += 1n;
            this.#value = v + 3n;
        }
    }
    const target = new Vault(x);
    const proxy = new Proxy(target, {
        set(t, key, v, receiver) {
            return Reflect.set(t, key, v, through ? receiver : t);
        }
    });
    const next = x + 2n;
    let assigned;
    let accepted;
    let threw = false;
    try {
        if (strict) {
            assigned = proxy.value = next;
        }
        else {
            accepted = Reflect.set(proxy, \"value\", next);
        }
    }
    catch {
        threw = true;
    }
    return { assigned, accepted, threw, value: target.value, attempts: audit.value };
}
function write_ensures(x, through, strict, result) {
    return result.assigned === (!through && strict ? x + 2n : undefined) &&
        result.accepted === (through || strict ? undefined : true) &&
        result.threw === through &&
        result.value === (through ? x + 1n : x + 5n) &&
        result.attempts === 1n;
}
"

example : ProgramCorrect tsSpec jsSpec := program_iff.mp (by rfl')
example : ProgramCorrect tsFalse jsFalse := program_iff.mp (by rfl')
example : ProgramCorrect tsDefault jsDefault := program_iff.mp (by rfl')

private def refusing : Program :=
  ⟨letters "write", letters "x", letters "Vault", letters "value", .lit 0, 1,
    .add .input (.lit 1), .input, .input, .add .input (.lit 2), .branch true false, some false⟩

private def bad : File := ⟨refusing,
  ⟨.constant none, .branch (.either .through .strict) none (some false),
   .either .through .strict, .constant (.add .input (.lit 1)), .lit 1⟩⟩

private def violation : Observation := ⟨0, false, false, none, some false, false, 2, 1⟩

private theorem mismatch : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')

example : Counterexample tsFault jsFault bad violation := mismatch.exposes (by rfl')
example : ¬ProgramCorrect tsFault jsFault := mismatch.refuted (o := violation) (by rfl')

-- A strict rejection and a false result retain the same counter and
-- private field, whereas a wrong receiver preserves only the counter.
example (x : Int) :
    refusing.observe x false true = ⟨x, false, true, none, none, true, x+2, 1⟩ ∧
    refusing.observe x false false = ⟨x, false, false, none, some false, false, x+2, 1⟩ ∧
    refusing.observe x true false = ⟨x, true, false, none, none, true, x+1, 1⟩ := by
  exact ⟨rfl, rfl, rfl⟩

example : readTS jsSpec = none := by decide +kernel
example : readJS tsSpec = none := by decide +kernel
example : readPair tsFalse jsFault = none := by decide +kernel
example : readPair tsFault jsSpec = none := by decide +kernel

private def short (bump := "+=1n;") (dest := "this.#value=v;")
    (receiver := "through?receiver:t") (status := "return false;")
    (strict := "assigned=proxy.value=next;") (key := "\"value\"")
    (caught := "threw=true;") (cond := "(through||strict)") (same := "x+1n") :=
  letters "export function write(x,through,strict){const audit={value:0n};
  class Vault{#value;constructor(v){this.#value=v+1n;}
  get value(){return this.#value;}set value(v){audit.value" ++ letters bump ++ letters dest ++
  letters "}}const target=new Vault(x);const proxy=new Proxy(target,{
    set(t,key,v,receiver){Reflect.set(t,key,v," ++ letters receiver ++ letters ");" ++
  letters status ++ letters "}});const next=x+2n;let assigned;let accepted;let threw=false;
  try{if(strict){" ++ letters strict ++ letters "}else{accepted=Reflect.set(proxy," ++ letters key ++
  letters ",next);}}catch{" ++ letters caught ++ letters "}
  return {assigned,accepted,threw,value:target.value,attempts:audit.value};}
  function write_ensures(x,through,strict,result){return result.assigned===undefined&&
  result.accepted===(through||strict?undefined:false)&&result.threw===" ++ letters cond ++
  letters "&&result.value===" ++ letters same ++ letters "&&result.attempts===1n;}"

example : readJS (short (status := "return false;")) = some bad := by decide +kernel

-- The postcondition's disjunction must be inside the equality.
example : [
  short (cond := "through||strict"), short (cond := "(through||x)"),
  short (same := "x*x"), short (caught := "threw=false;")
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel
example : [
  short (key := "\"other\""), short (key := "value"), short (key := "\"v\\u0061lue\""),
  short (strict := "assigned=target.value=next;"), short (strict := "proxy.value=next;")
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel
example : [
  short (bump := "+ =1n;"), short (dest := "this.# value=v;"), short (dest := ""),
  short (receiver := "through?receiver:target"), short (status := "return\nfalse;"),
  short (status := "return\rfalse;"), short (status := "return\r\nfalse;")
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel

end ECMA.Objects.Setter.ReadTests
