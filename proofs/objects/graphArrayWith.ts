export function replaceLast(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.with(-1, rows[0]);
    copy[1].n += x;
    return copy[0] === copy[1] ? rows[0].n + rows[1].n : 0n;
}

function replaceLast_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
