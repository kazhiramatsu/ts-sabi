export function expandValues(x: bigint): bigint {
    const values = [x, x + 1n];
    const out = values.flatMap(v => [v, 2n * v]).reverse().map(x => x + 1n);
    return out[0] + out[1] + out[2] + out[3] + x;
}

function expandValues_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 7n;
}
