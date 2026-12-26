export function clip(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    const copy = [...values].copyWithin(-4, -2).fill(1n, -1);
    return copy !== values ? copy[0] + copy[1] + copy[3] + values[3] : 0n;
}

function clip_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x + 1n;
}
