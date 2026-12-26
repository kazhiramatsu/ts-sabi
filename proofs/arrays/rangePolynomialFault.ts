export function missedRoot(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return [...xs].fill(c * (c - 1n) * (c + 1n) * (c - 2n) * (c + 2n), 123456789);
}

function missedRoot_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs].fill(0n, 123456789);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
