export function weighted(xs: readonly bigint[], factor: bigint): bigint {
    return xs.filter(x => x > 0n).map(x => x * factor).reduce((a, x) => a + x, 0n);
}

function weighted_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((sum, v) => v > 0n ? sum + v * factor : sum, 0n);
}
