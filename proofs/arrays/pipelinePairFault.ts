export function secondStep(xs: readonly bigint[]): bigint {
    return xs.reduce((a, x) => 2n * a + x, 0n);
}

function secondStep_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => 3n * a + x, 0n);
}
