export function fill(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const out = rows.reverse().fill({ n: rows[0].n + 1n }, 1);
    out[1].n += x;
    return out[1] === rows[2] ? out[0].n + rows[2].n : 0n;
}

function fill_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
