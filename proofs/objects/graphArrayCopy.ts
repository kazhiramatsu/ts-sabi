export function view(x: bigint): bigint {
    const rows = [{ n: x }, { n: 2n * x }, { n: 3n * x }];
    const copy = rows.toReversed().slice(0, 2);
    copy[0].n += x;
    copy[1] = rows[0];
    return copy !== rows ? rows[2].n + rows[1].n : 0n;
}

function view_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
