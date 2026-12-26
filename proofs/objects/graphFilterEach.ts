export function repeatedUpdate(x: bigint): bigint {
    const first = { n: x };
    const rows = [first, { n: x + 1n }, first];
    rows.filter(row => row.n === x).forEach(row => row.n += x);
    return first.n;
}

function repeatedUpdate_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
