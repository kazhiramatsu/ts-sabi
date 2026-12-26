export function indexed(x: bigint): bigint {
    const row = [x, x + 1n];
    const data = { ...row };
    data[0] += data[1];
    return data[0] - row[0];
}

function indexed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
