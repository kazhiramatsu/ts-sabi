export function mismatch(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x >= c);
}

function mismatch_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === !xs.every(v => v <= c);
}
