export function wrong(xs: readonly bigint[], factor: bigint): bigint {
    return xs.filter(x => x >= 0n).map(x => x + factor).reduce((a, x) => a + x, 0n);
}

function wrong_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((a, x) => x > 0n ? a + x + factor : a, 0n);
}
