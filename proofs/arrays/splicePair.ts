export function changePair(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.toSpliced(2, 2, -c, c * 2n);
}

function changePair_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 2), -c, c + c, ...xs.slice(4)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
