export function same(x: bigint): bigint {
    const a = { n: x };
    const out = Object.assign(a, { n: 2n * x });
    out.n += x;
    return a.n;
}

function same_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
