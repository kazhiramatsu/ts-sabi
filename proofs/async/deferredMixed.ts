export function deferredMixed(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    const out = Promise.any([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out;
}

function deferredMixed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
