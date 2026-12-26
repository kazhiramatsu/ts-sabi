export function clipped(values: readonly bigint[], limit: bigint): bigint {
    return values.filter(x => x < limit).map(x => limit - x)
        .reduce((total, gap) => total + gap, limit);
}

function clipped_ensures(xs: readonly bigint[], cap: bigint, result: bigint): boolean {
    return result === xs.reduce((a, v) => v < cap ? a + cap - v : a, cap);
}
