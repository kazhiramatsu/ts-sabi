export function deferredSettled(x: bigint): Promise<PromiseSettledResult<bigint>[]> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.allSettled([first.promise, second.promise]);
    second.reject(x + 1n);
    first.resolve(x - 1n);
    second.resolve(42n);
    first.reject(0n);
    return out;
}

function deferredSettled_ensures(x: bigint, result: PromiseSettledResult<bigint>[]): boolean {
    return result[0].status === "fulfilled" && result[0].value === x - 1n &&
        result[1].status === "rejected" && result[1].reason === x + 1n;
}
