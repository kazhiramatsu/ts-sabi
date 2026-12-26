export function use(x: bigint): bigint {
    const [y, z] = [x, 2n];
    return y * z;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x * 2n; }
