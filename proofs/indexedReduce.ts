// A single traversal in each implementation. The specifications use
// a separate transformation or query with its own parameter bindings.
export function weighted(xs: readonly bigint[]): bigint {
    return xs.reduce((sum, value, i) => sum + value * BigInt(i), 0n);
}

function weighted_ensures(xs: readonly bigint[], result: bigint): boolean {
    const terms = xs.map((x, k) => BigInt(k) * x);
    return result === terms.reduce((total, y) => y + total, 0n);
}

export function countMatches(xs: readonly bigint[]): bigint {
    return xs.reduce((n, x, i) => x === BigInt(i) ? n + 1n : n, 0n);
}

function countMatches_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === BigInt(xs.filter((value, pos) => value === BigInt(pos)).length);
}

export function allMatch(xs: readonly bigint[]): boolean {
    return xs.reduce((ok, x, i) => ok && x === BigInt(i), true);
}

function allMatch_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.every((value, pos) => value === BigInt(pos));
}

export function dot(xs: readonly bigint[], ys: readonly bigint[]): bigint {
    if (xs.length !== ys.length) return 0n;
    return xs.reduce((sum, x, i) => sum + x * ys[i], 0n);
}

function dot_ensures(xs: readonly bigint[], ys: readonly bigint[], result: bigint): boolean {
    if (xs.length !== ys.length) return result === 0n;
    const terms = xs.map((x, i) => ys[i] * x);
    return result === terms.reduce((s, y) => s + y, 0n);
}
