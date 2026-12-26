export function detach(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    const [, ...tail] = values;
    tail[0] += x;
    return values[1];
}

function detach_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x;
}
