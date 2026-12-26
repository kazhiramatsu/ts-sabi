export function badCount(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSpliced(0, 2);
}

function badCount_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 0), ...xs.slice(1)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
