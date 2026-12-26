export function repeat(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const out = rows.fill(rows[0]);
    out[2].n += x;
    return rows[1].n;
}

function repeat_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
