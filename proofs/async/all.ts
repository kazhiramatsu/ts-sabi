export function use(x: bigint): Promise<bigint[]> {
    return Promise.all([x, x < 0n ? Promise.reject(-x) : Promise.resolve(x + 1n), 3n * x]);
}
