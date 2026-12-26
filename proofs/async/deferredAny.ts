export function deferredAny(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    if (x < 0n) {
        second.reject(x);
    } else {
        second.resolve(x + 1n);
    }
    first.resolve(1n + x);
    second.resolve(42n);
    return out;
}

function deferredAny_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
