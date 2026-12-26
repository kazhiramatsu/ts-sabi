export function insertRows(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const copy = rows.toSpliced(1, 1, rows[0], { n: x + 1n });
    copy[1].n += copy[2].n;
    copy[3] = copy[0];
    return copy[0] === rows[0] ? rows[0].n + rows[1].n + rows[2].n : 0n;
}

function insertRows_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 1n;
}
