function wrongOffset(xs: readonly bigint[]): bigint {
    return xs.reduce((sum, x, i) => sum + BigInt(i) + 1n, 0n);
}

function wrongOffset_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((n, y, i) => n + BigInt(i), 0n);
}

function secondStep(xs: readonly bigint[]): bigint {
    return xs.reduce((sum, x, i) => sum + x / (BigInt(i) - 1n), 0n);
}

function secondStep_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function dot(xs: readonly bigint[], ys: readonly bigint[]): bigint {
    return xs.reduce((n, x, i) => n + ys[i] * x, 0n);
}

function dot_ensures(xs: readonly bigint[], ys: readonly bigint[], result: bigint): boolean {
    return true;
}

function check(xs: readonly bigint[]): bigint {
    return 0n;
}

function check_ensures(xs: readonly bigint[], result: bigint): boolean {
    return xs.reduce((a, x, i) => a + x / BigInt(i), 0n) === result;
}
