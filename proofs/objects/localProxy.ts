export function project(x: bigint): bigint {
    return new Proxy({ value: x + 1n }, { get: (t) => 2n * t.value - x }).value;
}
function project_ensures(x: bigint, result: bigint): boolean {
    return result === x + 2n && result > x;
}
