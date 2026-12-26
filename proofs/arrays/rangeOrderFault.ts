export function wrongOrder(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c, 0, 1).copyWithin(1, 0, 1);
}

function wrongOrder_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].copyWithin(1, 0, 1).fill(c, 0, 1);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
