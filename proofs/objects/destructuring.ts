export function unpack(x: bigint): bigint {
    const [first, , fallback = first + 2n, ...tail] = [x, 0n, undefined, 3n, 4n];
    const { pair: { left }, pivot, ...rest } = {
        pair: { left: first },
        pivot: fallback,
        right: tail[0]
    };
    const [u, , v] = [pivot, ...tail];
    const { right, key: original } = { ...rest, key: left };
    return original * right + u - v;
}

function unpack_ensures(x: bigint, result: bigint): boolean {
    return result === x * 3n + (x + 2n) - 4n;
}
