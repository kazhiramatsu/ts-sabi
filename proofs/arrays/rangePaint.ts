export function paintFour(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c + 1n, 0, 2).copyWithin(2, 0, 2);
}

function paintFour_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(1n + c, 0, 4);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
