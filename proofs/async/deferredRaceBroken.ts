export function deferredRaceBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    const out = Promise.race([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out;
}

function deferredRaceBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x - 1n;
}
