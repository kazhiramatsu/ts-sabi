export function sequence(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x, 4n * x];
    const current = values.reverse().slice(-3).copyWithin(1, 0, 2).with(-1, values[0]).reverse();
    return current[0] + current[1] + values[3];
}

function sequence_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x;
}
