export function removeFirst(xs: readonly bigint[]): readonly bigint[] {
    const out = [...xs];
    out.splice(0, 3);
    return out;
}

function removeFirst_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const expected = [...xs.slice(0, 0), ...xs.slice(3)];
    return result.length === expected.length && result.every((y, i) => y === expected[i]);
}
