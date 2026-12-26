export function deferredRaceChain(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.race([first.promise, second.promise]);
    if (x < 0n) {
        second.reject(x + 1n);
    } else {
        second.resolve(x);
    }
    first.resolve(x - 1n);
    return out.then(y => y + 1n).catch((e: bigint) => e).finally(() => {});
}

function deferredRaceChain_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
