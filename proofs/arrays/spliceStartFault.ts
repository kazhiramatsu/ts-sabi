export function badStart(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    out.splice(0, 1);
    return out;
}

function badStart_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 1), ...xs.slice(2)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
