export function limit(x: bigint): bigint {
    const row = [x, 1n];
    row[0] += row[1];
    return row[0];
}

function limit_ensures(x: bigint, result: bigint): boolean {
    return result <= 1000000000000000000000000000000n;
}
