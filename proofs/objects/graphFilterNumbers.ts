export function above(x: bigint): bigint {
    const values = [x - 1n, x, x + 1n, x + 2n];
    return values.filter((v: bigint): boolean => v > x).reduce((sum, v) => sum + v, 0n);
}

function above_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 3n;
}
