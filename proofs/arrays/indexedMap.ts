export function indexed(xs: readonly bigint[], delta: bigint): readonly bigint[] {
    return xs.map((x, i) => x + BigInt(i) + delta);
}

function indexed_ensures(xs: readonly bigint[], delta: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === xs[i] + BigInt(i) + delta);
}
