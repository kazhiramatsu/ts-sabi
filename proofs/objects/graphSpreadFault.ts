export function shared(x: bigint): bigint {
    const rows = [{ n: x }];
    const copy = [...rows];
    copy[0].n += x;
    return rows[0].n;
}

function shared_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
