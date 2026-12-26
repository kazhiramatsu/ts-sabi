export function replace(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    let cursor = rows[0];
    rows[0] = { ...cursor, n: cursor.n + rows[1].n };
    cursor = { n: cursor.n + 1n };
    rows[1] = cursor;
    cursor.n += 2n;
    return rows[0] !== rows[1] ? rows[0].n + rows[1].n : 0n;
}

function replace_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x + 3n;
}
