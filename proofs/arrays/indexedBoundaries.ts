export function byIndex(xs: readonly bigint[], c: bigint): readonly bigint[] {
    return xs.map((x, i) => 2n * BigInt(i) + 1n <= 9n ? x + c : x - c);
}

function byIndex_ensures(xs: readonly bigint[], c: bigint, result: readonly bigint[]): boolean {
    return result.length === xs.length && result.every((y, i) => y === (5n > BigInt(i) ? xs[i] + c : xs[i] - c));
}
