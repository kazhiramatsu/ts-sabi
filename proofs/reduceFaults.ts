function missing(xs: readonly bigint[]): bigint {
    return xs.reduce((sum, x) => sum + x, xs[0]);
}

function missing_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function receiver(xs: readonly bigint[]): bigint {
    return xs.map(x => 1n / x).reduce((a, x) => a + x, xs[1]);
}

function receiver_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function stepFailure(xs: readonly bigint[]): bigint {
    return xs.reduce((acc, x) => acc / x, 1n);
}

function stepFailure_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function badCheck(xs: readonly bigint[]): bigint {
    return 0n;
}

function badCheck_ensures(xs: readonly bigint[], result: bigint): boolean {
    const ignored = xs.reduce((acc, x) => acc % x, 0n);
    return result === 0n;
}
