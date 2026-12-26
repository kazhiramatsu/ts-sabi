export function hasRoot(values: readonly bigint[], n: bigint): boolean {
    return values.find(x => x * x === n) !== undefined;
}

function hasRoot_ensures(xs: readonly bigint[], target: bigint, result: boolean): boolean {
    return result === (xs.findLastIndex(y => target === y * y) >= 0);
}
