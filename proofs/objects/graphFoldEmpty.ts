export function emptySeed(x: bigint): bigint {
    const values = [x, 2n * x];
    return values.slice(2).reduceRight((acc, v) => acc + v, x + 1n);
}

function emptySeed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
