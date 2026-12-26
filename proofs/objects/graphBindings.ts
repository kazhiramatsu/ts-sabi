export function select(x: bigint): bigint {
    const table = { rows: [{ n: x }, { n: 3n * x + 7n }] };
    let cursor = table.rows[0];
    cursor.n += x;
    const saved = cursor;
    cursor = table.rows[1];
    let subtotal = saved.n;
    cursor.n -= subtotal;
    const after = cursor;
    cursor = saved;
    subtotal += after.n;
    cursor.n += 4n;
    return saved !== after ? subtotal + cursor.n : 0n;
}

function select_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 11n;
}
