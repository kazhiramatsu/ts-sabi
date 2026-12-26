export function badValue(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSpliced(1, 2, c);
}

function badValue_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), c + 1n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
