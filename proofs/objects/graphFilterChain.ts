export function selectedSum(x: bigint): bigint {
    const first = { n: x };
    const second = { n: x };
    const third = { n: x + 1n };
    const rows = [first, second, third, first];
    const selected = rows.filter(row => row !== second).map(row => row.n);
    return selected.reduceRight((a, b) => 2n * a + b, 0n);
}

function selectedSum_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 2n;
}
