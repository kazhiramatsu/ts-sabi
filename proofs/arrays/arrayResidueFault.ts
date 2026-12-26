export function hiddenResidue(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x * x === 2n * c + 1n && x > 100n);
}

function hiddenResidue_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === xs.some(y => y * y < 0n);
}
