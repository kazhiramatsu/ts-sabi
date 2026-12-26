export function capture(x: bigint): bigint {
    const pair = { left: { n: x }, right: { n: 0n } };
    let cursor = pair.left;
    cursor.n += 1n;
    const cached = cursor.n;
    cursor = pair.right;
    pair.left = cursor;
    cursor.n = cached - 1n;
    return pair.right.n;
}

function capture_ensures(x: bigint, result: bigint): boolean {
    return result === 0n;
}
