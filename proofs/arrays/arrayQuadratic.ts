export function triangular(xs: readonly bigint[], c: bigint): boolean {
    return xs.findLast(x => x * x + x <= 2n * c) !== undefined;
}

function triangular_ensures(xs: readonly bigint[], c: bigint, result: boolean): boolean {
    return result === !xs.every(y => y * (y + 1n) > c + c);
}
