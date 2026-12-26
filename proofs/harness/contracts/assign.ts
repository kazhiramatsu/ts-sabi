export function use(x: bigint): bigint {
    return Object.assign({ value: 0n }, { value: x }).value;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x; }
