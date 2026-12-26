class Base {
    static #n: bigint = 2n;
    static {
        this.#n += 3n;
    }
    static get value(): bigint {
        return Base.#n;
    }
    static has(item: object): boolean {
        return #n in item;
    }
}

class Counter extends Base {
    static #n: bigint = 4n;
    static {
        this.#n += super.value;
    }
    static step(delta: bigint): bigint {
        if (super.has(this) || !(#n in this)) {
            return 0n;
        }
        this.#n += delta;
        return this.#n + super.value;
    }
}

export function tick(delta: bigint): bigint {
    return Counter.step(delta);
}

function tick_ensures(
    initial: bigint,
    base: bigint,
    before: bigint,
    delta: bigint,
    after: bigint,
    result: bigint,
    baseBrand: boolean,
    ownBrand: boolean
): boolean {
    return initial === 9n && base === 5n && !baseBrand && ownBrand &&
        after === initial + delta && result === after + base;
}
