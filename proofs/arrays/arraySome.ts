export function hasAbove(xs: readonly bigint[], c: bigint): boolean {
    return xs.some(x => x > c);
}

function hasAbove_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === !xs.every(x => x <= c);
}
