export function forgottenRoot(xs: readonly bigint[]): bigint {
    return xs.filter(x => x * x === 15241578750190521n).reduce((a, x) => a + 1n, 0n);
}

function forgottenRoot_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => a, 0n);
}
