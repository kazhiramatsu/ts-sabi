interface Outcome {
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
        else { accepted = Reflect.set(proxy, "value", next); }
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
