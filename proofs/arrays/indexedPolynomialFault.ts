export function missedFourth(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((x, i) => x + x * c * BigInt(i) * (BigInt(i) - 1n) * (BigInt(i) - 2n));
}

function missedFourth_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === xs[i]);
}
