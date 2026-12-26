export function move(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    values.copyWithin(1, 0, 3);
    return values[3];
}

function move_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
