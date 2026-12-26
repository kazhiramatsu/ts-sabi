export function deferredRaceChainPending(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.race([first.promise, second.promise]);
    return out.catch((e: bigint) => e).finally(() => { throw x; });
}

function deferredRaceChainPending_rejects(x: bigint, error: bigint): boolean {
    return error === x;
}
