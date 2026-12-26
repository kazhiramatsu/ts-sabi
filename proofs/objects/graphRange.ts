export function rotate(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }, { n: 4n * x }];
    const first = rows[0];
    const out = rows.copyWithin(1, 0, 3).reverse();
    out[1].n += first.n;
    return out === rows ? rows[0].n + rows[1].n + rows[2].n + rows[3].n : 0n;
}

function rotate_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x;
}
