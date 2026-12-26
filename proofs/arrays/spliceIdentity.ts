export function identity(xs: readonly bigint[]): readonly bigint[] {
    return xs.toSpliced(1, 0);
}

function identity_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 3), ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
