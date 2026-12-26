export function use(x: bigint): Promise<bigint> {
    return Promise.any([Promise.reject(x), x < 0n ? Promise.reject(x - 1n) : x + 1n]);
}
