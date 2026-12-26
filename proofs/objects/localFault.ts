export function increase(x: bigint): bigint {
    return new Proxy({ value: x }, { get: (t) => t.value + 1n }).value;
}
function increase_ensures(x: bigint, result: bigint): boolean {
    return result <= 12n;
}
