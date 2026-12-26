export function wrongBoundary(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c, 4294967294);
}

function wrongBoundary_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
