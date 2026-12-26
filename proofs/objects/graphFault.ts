export function shallow(x: bigint): bigint {
    const item = { n: x };
    const left = { item };
    const right = { item: { n: x } };
    Object.assign(right, left);
    right.item.n += x;
    return item.n;
}

function shallow_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
