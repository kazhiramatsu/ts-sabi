// A counted header alone does not justify a read from another array.
function unchecked(xs: readonly bigint[], ys: readonly bigint[]): bigint {
    let total = 0n;
    for (let i = 0; i < xs.length; i++) {
        total += xs[i] * ys[i];
    }
    return total;
}

function unchecked_ensures(xs: readonly bigint[], ys: readonly bigint[], result: bigint): boolean {
    return true;
}

// A computed subscript must be checked even on the current array.
function next(xs: readonly bigint[]): bigint {
    let sum = 0n;
    for (let i = 0; i < xs.length; ++i) {
        sum += xs[i + 1];
    }
    return sum;
}

function next_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function second(xs: readonly bigint[]): bigint {
    let sum = 0n;
    for (let j = 0; j < xs.length; j++) {
        if (j === 0) continue;
        sum += xs[j] / (BigInt(j) - 1n);
    }
    return sum;
}

function second_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function skipped(xs: readonly bigint[]): bigint {
    if (xs.length === 0) return 0n;
    let sum = 0n;
    for (let i = 0; i < xs.length; i++) {
        if (i === 0) continue;
        sum += xs[i];
    }
    return sum;
}

function skipped_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((total, x) => total + x, 0n);
}
