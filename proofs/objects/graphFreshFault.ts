export function independent(x: bigint): bigint {
    const a = { n: x };
    const out = Object.assign({}, a);
    out.n += x;
    return a.n;
}

function independent_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
