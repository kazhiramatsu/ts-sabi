export function use(x: bigint): bigint {
    let hits = 0n;
    function Box(this: { value: bigint }, v: bigint) {
        this.value = new.target === Box ? v + x : v + x;
    }
    const Bound = Box.bind({ value: 0n }, 5n);
    Object.defineProperty(Bound, "prototype", {
        get() {
            hits += 1n;
            return Box.prototype;
        }
    });
    const item = Reflect.construct(Box, [5n], Bound);
    return item.value + hits;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 6n - x;
}
