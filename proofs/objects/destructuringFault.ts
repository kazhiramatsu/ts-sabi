export function twice(x: bigint): bigint {
    const [y, z] = [x, 2n];
    return y * z;
}

function twice_ensures(x: bigint, result: bigint): boolean {
    return result === x * 3n;
}
