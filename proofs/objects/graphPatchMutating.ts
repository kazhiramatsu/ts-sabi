export function exchange(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const middle = rows[1];
    const removed = rows.splice(-2, 2, rows[2], rows[0]);
    removed[0].n += rows[1].n;
    removed[1].n += rows[2].n;
    return removed[0] === middle ? middle.n + rows[1].n + rows[2].n : 0n;
}

function exchange_ensures(x: bigint, result: bigint): boolean {
    return result === 10n * x;
}
