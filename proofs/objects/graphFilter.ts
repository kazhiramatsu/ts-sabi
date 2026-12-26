export function retained(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    const matching = rows.filter(row => row === first);
    matching[1].n += x;
    matching[0] = second;
    return rows[0].n + rows[1].n;
}

function retained_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
