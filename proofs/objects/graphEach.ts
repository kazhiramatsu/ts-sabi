export function accrue(x: bigint): bigint {
    const first = { n: x };
    const second = { n: 2n * x };
    const rows = [first, second, first];
    let total = 0n;
    rows.forEach(row => {
        total += row.n;
        row.n += x;
    });
    return total + first.n + second.n;
}

function accrue_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x;
}
