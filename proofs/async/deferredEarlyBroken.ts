export function deferredEarlyBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.any([first.promise, second.promise]);
    return out;
}

function deferredEarlyBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
