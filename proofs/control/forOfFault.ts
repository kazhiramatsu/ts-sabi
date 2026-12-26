export function truncated(xs: readonly bigint[]): bigint {
    let total = 0n;
    for (const x of xs) {
        if (x === 0n) break;
        total += x;
    }
    return total;
}

function truncated_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((sum, x) => sum + x, 0n);
}
