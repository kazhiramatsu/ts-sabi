function firstOr(xs: readonly bigint[], fallback: bigint): bigint {
    if (xs.length === 0) return fallback;
    return xs[0];
}

function firstOr_ensures(xs: readonly bigint[], fallback: bigint, result: bigint): boolean {
    return xs.length > 0 ? result === xs[0] : result === fallback;
}

function spread(xs: readonly bigint[]): bigint {
    if (xs.length < 2) return 0n;
    return xs[xs.length - 1] - xs[0];
}

function spread_ensures(xs: readonly bigint[], result: bigint): boolean {
    return xs.length >= 2 ? xs[0] + result === xs[xs.length - 1] : result === 0n;
}

function totalLength(xs: readonly bigint[], ys: readonly bigint[]): bigint {
    return BigInt(xs.length) + BigInt(ys.length);
}

function totalLength_ensures(xs: readonly bigint[], ys: readonly bigint[], result: bigint): boolean {
    return result >= 0n && (result === 0n) === (xs.length === 0 && ys.length === 0);
}

function join(x: string, y: string): string {
    if (BigInt(x.length) + 2n + BigInt(y.length) > 9007199254740991n) return "";
    return x + "🌱" + y;
}

function join_ensures(x: string, y: string, result: string): boolean {
    const size = BigInt(x.length) + 2n + BigInt(y.length);
    return size > 9007199254740991n ? result === "" : BigInt(result.length) === size;
}
