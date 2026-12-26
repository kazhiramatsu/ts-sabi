export function adjusted(values: readonly bigint[]): bigint {
    return values.map(v => v * v).filter(x => x !== 0n)
        .map(square => square + 1n).reduce((total, x) => total + x, 0n);
}

function adjusted_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, v) => v * v === 0n ? a : a + v * v + 1n, 0n);
}
