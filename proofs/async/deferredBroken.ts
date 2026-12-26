export function deferredBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    return out;
}

function deferredBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x - 1n;
}
