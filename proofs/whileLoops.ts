// The counter increment is a separate, mandatory statement in the body.
export function weighted(xs: readonly bigint[]): bigint {
    let sum = 0n;
    let i = 0;
    while (i < xs.length) {
        sum += xs[i] * BigInt(i);
        i++;
    }
    return sum;
}

function weighted_ensures(xs: readonly bigint[], result: bigint): boolean {
    const terms = xs.map((x, k) => BigInt(k) * x);
    return result === terms.reduce((total, y) => y + total, 0n);
}

export function countMatches(xs: readonly bigint[]): bigint {
    let k = 0;
    let count = 0n;
    while (k < xs.length) {
        if (xs[k] === BigInt(k)) {
            count += 1n;
        }
        ++k;
    }
    return count;
}

function countMatches_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === BigInt(xs.filter((value, pos) => value === BigInt(pos)).length);
}

export function allMatch(xs: readonly bigint[]): boolean {
    let ok = true;
    let i = 0;
    while (i < xs.length) {
        ok &&= xs[i] === BigInt(i);
        i += 1;
    }
    return ok;
}

function allMatch_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.every((value, pos) => value === BigInt(pos));
}

export function dot(xs: readonly bigint[], ys: readonly bigint[]): bigint {
    if (xs.length !== ys.length) return 0n;
    let total = 0n;
    let i = 0;
    while (i < xs.length) {
        total += xs[i] * ys[i];
        i = i + 1;
    }
    return total;
}

function dot_ensures(xs: readonly bigint[], ys: readonly bigint[], result: bigint): boolean {
    if (xs.length !== ys.length) return result === 0n;
    const terms = xs.map((x, i) => ys[i] * x);
    return result === terms.reduce((s, y) => s + y, 0n);
}
