class Box {
    #x = 0n;
    get value(): bigint { return this.#x; }
    set value(v: bigint) { this.#x = v + 1n; }
}
export function use(x: bigint): bigint {
    const b = new Box();
    b.value = x;
    return b.value;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x + 1n; }
