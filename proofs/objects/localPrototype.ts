export function lookup(x: bigint): bigint {
    return Object.setPrototypeOf({}, { value: 5n - x }).value;
}
function lookup_ensures(x: bigint, result: bigint): boolean {
    return result + x === 5n;
}
