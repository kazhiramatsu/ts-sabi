export function repeated(x: bigint): bigint {
    const rows = [{ n: x }];
    const copy = rows.concat(rows);
    copy[1].n += x;
    return rows[0].n;
}

function repeated_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
