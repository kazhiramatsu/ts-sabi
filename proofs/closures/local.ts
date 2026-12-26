export function use(x: bigint): bigint {
    const add = (y: bigint) => y + x;
    return add(3n);
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x + 3n; }
