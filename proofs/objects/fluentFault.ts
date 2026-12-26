class Counter {
    #n = 0n;
    add(v: bigint): this {
        this.#n += v;
        return this;
    }
    get value(): bigint {
        return this.#n;
    }
}

class Repeater extends Counter {
    twice(v: bigint): this {
        return this.add(v).add(v);
    }
}

export function once(x: bigint): bigint {
    const item = new Repeater();
    const last = item.add(x).twice(item.value);
    return last.value;
}

function once_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
