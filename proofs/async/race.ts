export function use(x: bigint): Promise<bigint> {
    return Promise.race([x < 0n ? Promise.reject(x) : Promise.resolve(x + 1n), -x]);
}
