export function lastPair(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toReversed().fill(c, 0, 2).reverse();
}

function lastPair_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(c, -2);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
