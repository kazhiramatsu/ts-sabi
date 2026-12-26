export function deferredRejects(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    second.reject(x + 1n);
    first.reject(x - 1n);
    first.resolve(0n);
    return out;
}

function deferredRejects_rejects(x: bigint, error: AggregateError): boolean {
    return error.errors[0] === x - 1n && error.errors[1] === x + 1n;
}
