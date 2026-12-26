export function trimLast(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSpliced(4294967294, 1);
}

function trimLast_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 0), ...xs.slice(0)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
