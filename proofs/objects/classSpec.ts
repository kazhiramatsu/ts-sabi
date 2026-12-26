class Base {
    #n = 2n;

    get value(): bigint {
        return this.#n;
    }

    set value(v: bigint) {
        this.#n = v;
    }
}

class Child extends Base {
    #n = 1n;

    get value(): bigint {
        return super.value + this.#n;
    }

    set value(v: bigint) {
        super.value = v - this.#n;
    }
}

export function adjust(delta: bigint): bigint {
    const item = new Child();
    item.value = item.value + delta;
    return item.value;
}

function adjust_ensures(
    delta: bigint,
    result: bigint,
    baseValue: bigint,
    childValue: bigint,
    calls: string
): boolean {
    return result === delta + 3n &&
        baseValue === delta + 2n &&
        childValue === 1n &&
        result === baseValue + childValue &&
        calls === "child.get,base.get,child.set,base.set,child.get,base.get";
}
