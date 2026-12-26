export function deferredRaceFinally(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.race([first.promise, second.promise]);
    return out.then(y => y + 1n).finally(() => { throw x - 2n; });
}

function deferredRaceFinally_rejects(x: bigint, error: bigint): boolean {
    return error === x - 2n;
}
