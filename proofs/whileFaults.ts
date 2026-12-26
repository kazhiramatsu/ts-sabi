function pastEnd(xs: readonly bigint[]): bigint {
    let i = 0;
    let sum = 0n;
    while (i < xs.length) {
        sum += xs[i];
        i++;
    }
    return sum + xs[i];
}

function pastEnd_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

// The state is discarded, but each division still runs.
function discarded(xs: readonly bigint[]): number {
    let n = 1n;
    let j = 0;
    while (j < xs.length) {
        n /= xs[j];
        ++j;
    }
    return j;
}

function discarded_ensures(xs: readonly bigint[], result: number): boolean {
    return Object.is(result, xs.length);
}

function count(xs: readonly boolean[]): bigint {
    let k = 0;
    let total = 0n;
    while (k < xs.length) {
        if (xs[k]) total += 1n;
        k += 1;
    }
    return BigInt(k);
}

function count_ensures(xs: readonly boolean[], result: bigint): boolean {
    return result === BigInt(xs.filter(x => x).length);
}

function trivial(xs: readonly bigint[]): bigint {
    return 0n;
}

function trivial_ensures(xs: readonly bigint[], result: bigint): boolean {
    let i = 0;
    let copy = result;
    while (i < xs.length) {
        copy += xs[i];
        i = i + 1;
    }
    return copy / BigInt(i) === result;
}
