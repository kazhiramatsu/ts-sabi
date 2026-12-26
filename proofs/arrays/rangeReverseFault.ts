export function wrongReverse(xs: readonly bigint[]): readonly bigint[] {
    return xs.toReversed();
}

function wrongReverse_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
