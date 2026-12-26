export function weighted(x: bigint): bigint {
    const values = [x, 2n * x, 3n * x];
    return values.reduceRight((acc, v) => 2n * acc + v);
}

function weighted_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x;
}
