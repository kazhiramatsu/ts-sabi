export function duplicate(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = [...rows];
    const shared = copy[0];
    copy[0] = rows[1];
    copy[1].n += 5n;
    shared.n -= 1n;
    return rows !== copy ? rows[0].n + rows[1].n : 0n;
}

function duplicate_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 4n;
}
