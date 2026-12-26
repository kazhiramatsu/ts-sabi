export function deferredPending(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    first.reject(x);
    first.resolve(x);
    return out;
}

function deferredPending_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
