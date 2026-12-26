export function snapshot(x: bigint): bigint {
    const pair = { left: { n: x, tag: 2n }, right: { n: x + 4n, tag: 7n } };
    const saved = pair.left;
    Object.assign(pair.left, { n: pair.right.n }, { tag: pair.left.n });
    pair.left.n += 1n;
    return saved.n + pair.left.tag;
}

function snapshot_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 5n;
}
