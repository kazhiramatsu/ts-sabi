export function shallow(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toReversed();
    copy[0].n += x;
    return rows[1].n;
}

function shallow_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
