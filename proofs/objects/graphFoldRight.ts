export function directions(x: bigint): bigint {
    const values = [x, 2n * x, 4n * x];
    const left = values.reduce((a, b) => a - b);
    const right = values.reduceRight((a, b) => a - b);
    return right - left;
}

function directions_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x;
}
