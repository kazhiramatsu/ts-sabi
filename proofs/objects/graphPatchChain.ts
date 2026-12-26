export function replaceTail(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    const out = values.reverse().splice(1, 9, values[2], values[1]).toSpliced(-1, 0, x + 1n).toReversed();
    return out[0] + out[1] + out[2] + values[0] + values[1];
}

function replaceTail_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x + 1n;
}
