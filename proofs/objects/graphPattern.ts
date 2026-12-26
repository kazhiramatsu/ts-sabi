export function swap(x: bigint): bigint {
    const pair = { left: { n: x }, right: { n: x + 1n } };
    let a = pair.left;
    let b = pair.right;
    [a, b] = [b, a];
    a.n += 2n * x;
    return b === pair.left ? pair.right.n : 0n;
}

function swap_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 1n;
}
