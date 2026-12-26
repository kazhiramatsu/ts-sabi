export function oddRoot(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x * x === 2n * c + 1n);
}

function oddRoot_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === (xs.findIndex(y => y * y - 1n === c * 2n) !== -1);
}
