// Reject fractional keys, NaN, infinities and out-of-range integers.
export function getOr(xs: readonly bigint[], i: number, fallback: bigint): bigint {
    if (!Number.isInteger(i)) return fallback;
    if (i < 0 || i >= xs.length) return fallback;
    return xs[i];
}

function getOr_ensures(xs: readonly bigint[], i: number, fallback: bigint, result: bigint): boolean {
    return Number.isInteger(i) && i >= 0 && xs.length > i
        ? result === xs[i] : result === fallback;
}
