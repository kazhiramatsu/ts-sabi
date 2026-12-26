export function weightRoots(xs: readonly bigint[], c: bigint): bigint {
    return xs.filter(x => x * x === c).map(x => x + 1n).reduce((a, x) => a + x * x, 0n);
}

function weightRoots_ensures(xs: readonly bigint[], c: bigint, result: bigint): boolean {
    return result === xs.reduce((a, v) => v * v !== c ? a : a + v * v + 2n * v + 1n, 0n);
}
