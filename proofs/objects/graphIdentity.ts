export function identify(x: bigint): bigint {
    const left = { n: x };
    const right = { n: x };
    const pair = { current: left, previous: left };
    pair.current = left === right ? left : right;
    pair.current.n += 4n;
    return pair.previous === left ? pair.current.n - left.n : 0n;
}

function identify_ensures(x: bigint, result: bigint): boolean {
    return result >= 4n && result <= 4n;
}
