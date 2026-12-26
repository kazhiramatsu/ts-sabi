interface Outcome {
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
