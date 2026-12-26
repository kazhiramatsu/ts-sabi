export function offByOne(xs: readonly bigint[]): bigint {
    return xs.map(x => x * x).reduce((a, x) => a + x, 1n);
}

function offByOne_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => a + x * x, 0n);
}
