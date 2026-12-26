export function use(x: bigint): Promise<PromiseSettledResult<bigint>[]> {
    return Promise.allSettled([Promise.resolve(x * x), Promise.reject(-x), x + 1n]);
}
