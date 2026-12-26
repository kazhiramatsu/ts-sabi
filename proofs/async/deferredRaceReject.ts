export function deferredRaceReject(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    const out = Promise.race([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out;
}

function deferredRaceReject_rejects(x: bigint, error: bigint): boolean {
    return error === x + 1n;
}
