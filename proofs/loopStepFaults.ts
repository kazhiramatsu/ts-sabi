// The last update cannot erase a fault from an earlier statement.
function overwritten(xs: readonly bigint[]): bigint {
    let n = 1n;
    for (let i = 0; i < xs.length; i++) {
        n /= xs[i];
        n = 0n;
    }
    return n;
}

function overwritten_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function unused(xs: readonly bigint[]): bigint {
    let n = 0n;
    for (const x of xs) {
        const discarded = 1n % x;
        n += x;
    }
    return n;
}

function unused_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function wrongOrder(xs: readonly bigint[]): bigint {
    let total = 0n;
    for (const x of xs) {
        total += x;
        total *= 2n;
    }
    return total;
}

function wrongOrder_ensures(xs: readonly bigint[], result: bigint): boolean {
    let expected = 0n;
    for (const x of xs) {
        expected *= 2n;
        expected += x;
    }
    return result === expected;
}
