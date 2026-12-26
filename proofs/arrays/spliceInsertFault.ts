export function oneMissing(xs: readonly bigint[], c: bigint): readonly bigint[] {
    const out = [...xs];
    out.splice(1, 2, c + 1n);
    return out;
}

function oneMissing_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), 1n + c, 7n, ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
