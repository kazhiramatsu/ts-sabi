export function deferredAllPending(x: bigint): Promise<bigint[]> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    const out = Promise.all([first.promise, second.promise]);
    second.reject(x);
    return out;
}

function deferredAllPending_ensures(x: bigint, result: bigint[]): boolean {
    return result[0] === x - 1n && result[1] === x + 1n;
}
