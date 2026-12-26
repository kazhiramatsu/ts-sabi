export function deferredAllReject(x: bigint): Promise<bigint[]> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.all([first.promise, second.promise]);
    second.reject(x + 1n);
    second.resolve(0n);
    return out;
}

function deferredAllReject_rejects(x: bigint, error: bigint): boolean {
    return error === x + 1n;
}
