export function deferredRace(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.race([first.promise, second.promise]);
    first.reject(0n);
    return out;
}

function deferredRace_ensures(x: bigint, result: bigint): boolean {
    return result === x - 1n;
}
