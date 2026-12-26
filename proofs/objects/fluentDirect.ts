class Count {
    #n: bigint = -1n;

    add(delta: bigint): this {
        this.#n += delta;
        return this;
    }

    get value(): bigint {
        return this.#n;
    }
}

class Derived extends Count {
    twice(amount: bigint): this {
        return this.add(amount).add(amount);
    }
}

export function twiceCurrent(x: bigint): bigint {
    const item = new Derived();
    return item.add(x).twice(2n * x).add(item.value).value;
}

function twiceCurrent_ensures(x: bigint, result: bigint): boolean {
    return result === 10n * x - 2n;
}
