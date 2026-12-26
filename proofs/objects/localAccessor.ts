class Box {
    #x: bigint = -3n;
    get value(): bigint {
        return this.#x;
    }
    set value(v: bigint) {
        this.#x = v * 3n - 2n;
    }
}

export function adjust(x: bigint): bigint {
    const box = new Box();
    box.value = x + 1n;
    return box.value;
}
function adjust_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 1n;
}
