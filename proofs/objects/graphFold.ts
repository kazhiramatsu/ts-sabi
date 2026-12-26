export function total(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x + 1n }, { n: 3n * x }];
    return rows.map(row => row.n).reduce((sum: bigint, value: bigint): bigint => sum + value, x);
}

function total_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
