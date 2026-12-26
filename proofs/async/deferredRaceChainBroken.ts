export function deferredRaceChainBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    const out = Promise.race([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out.then(y => y + 1n).finally(() => {});
}

function deferredRaceChainBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
