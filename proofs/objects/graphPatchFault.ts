export function retain(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }];
    const copy = rows.toSpliced(1);
    copy[0].n += x;
    return rows[0].n;
}

function retain_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
