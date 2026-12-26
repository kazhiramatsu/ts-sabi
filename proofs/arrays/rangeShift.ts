export function movePair(xs: readonly bigint[]): readonly bigint[] {
    return [...xs].copyWithin(1, 0, 2);
}

function movePair_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs].copyWithin(2, 1, 2).copyWithin(1, 0, 1);
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
