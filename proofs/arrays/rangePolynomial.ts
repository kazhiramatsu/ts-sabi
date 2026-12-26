export function expandLast(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toReversed().fill((c + 1n) * (c + 1n), 0, 1000000000).reverse();
}

function expandLast_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(c * c + 2n * c + 1n, -1000000000);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
