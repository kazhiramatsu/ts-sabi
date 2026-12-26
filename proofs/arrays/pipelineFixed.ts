export function fixedPoint(xs: readonly bigint[], c: bigint): bigint {
    return xs.reduce((a, x) => 2n * a - c, c);
}

function fixedPoint_ensures(xs: readonly bigint[], c: bigint, result: bigint): boolean {
    return result === xs.reduce((a, x) => 3n * a - 2n * c, c);
}
