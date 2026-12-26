export function positives(xs: readonly bigint[]): bigint {
    let total = 0n;
    items: for (const value of xs) {
        if (value < 0n) continue items;
        total += value;
    }
    return total;
}

function positives_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, v) => v >= 0n ? a + v : a, 0n);
}
