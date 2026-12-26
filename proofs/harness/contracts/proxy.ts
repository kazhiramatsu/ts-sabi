export function use(x: bigint): bigint {
    return new Proxy({ value: x }, { get: (t) => t.value + 1n }).value;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x + 1n; }
