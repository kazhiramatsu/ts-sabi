class Counter {
    ;
    #n = 1n;
    ;
    add(v: bigint): this {
        this.#n += v;
        return this;
    }
    ;
    get value(): bigint {
        return this.#n;
    }
    ;
}

class Repeater extends Counter {
    ;
    twice(v: bigint): this {
        return this.add(v).add(v);
    }
    ;
}

export function tally(x: bigint): bigint {
    const item = new Repeater();
    const result = item.add(x).twice(item.value + 1n).add(3n);
    return result === item ? result.value : 0n;
}

function tally_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 8n;
}
