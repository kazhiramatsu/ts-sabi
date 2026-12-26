export function copy(x: bigint): bigint {
    return Object.assign({}, { value: 2n * x + 1n }).value;
}
function copy_ensures(x: bigint, result: bigint): boolean {
    return result === x + x + 1n;
}
