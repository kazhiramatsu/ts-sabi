export function reorder(x: bigint): bigint {
    const rows = [{ n: x, extra: 2n }, { n: x + 1n, extra: 3n }];
    const table = { rows, backup: rows[0] };
    const first = table.rows[0];
    table.rows[0] = table.rows[1];
    table.rows[1].n += first.extra;
    table.backup.n -= table.rows[0].extra;
    return first !== rows[0] ? table.rows[0].n - first.n : 0n;
}

function reorder_ensures(x: bigint, result: bigint): boolean {
    return result === 6n;
}
