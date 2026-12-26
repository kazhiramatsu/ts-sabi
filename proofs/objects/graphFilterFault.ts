export function identicalFields(x: bigint): bigint {
    const left = { n: x };
    const right = { n: x };
    const rows = [left, right];
    rows.filter(row => row === left).forEach(row => row.n += x);
    return right.n;
}

function identicalFields_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
