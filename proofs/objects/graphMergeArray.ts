export function insert(x: bigint): bigint {
    const first = [{ n: x }, { n: 2n * x }];
    const second = [{ n: x + 1n }];
    const rows = [second[0], ...first, ...second, first[0]];
    rows[0].n += rows[1].n;
    rows[1] = rows[2];
    rows[4].n += 2n;
    return rows[0] === rows[3] ? first[0].n + second[0].n : 0n;
}

function insert_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 3n;
}
