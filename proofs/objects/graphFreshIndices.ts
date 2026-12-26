export function indexed(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const metadata = { tag: 1n };
    const table = Object.assign({}, metadata, rows);
    table[1].n += table[0].n;
    return rows[1].n + table.tag;
}

function indexed_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 1n;
}
