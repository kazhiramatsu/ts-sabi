export function forward(x: bigint): bigint {
    const rows = [x, 2n * x, 3n * x];
    [rows[1], rows[2]] = rows;
    return rows[2];
}

function forward_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
