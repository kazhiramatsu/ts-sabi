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
