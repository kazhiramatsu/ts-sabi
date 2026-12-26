export function snapshot(x: bigint): bigint {
    const before = { n: x + 1n };
    const after = { n: x + 100n };
    const dst = { n: 2n * x, later: before };
    const source = { later: after };
    Object.assign(dst, source, dst.later);
    dst.later.n += dst.n;
    return dst.n + after.n;
}

function snapshot_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 102n;
}
