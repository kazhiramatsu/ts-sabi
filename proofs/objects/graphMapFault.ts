export function duplicate(x: bigint): bigint {
    const rows = [{ n: x }];
    const copies = rows.flatMap(row => [row, row]);
    copies[1].n += x;
    return copies[0].n;
}

function duplicate_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
