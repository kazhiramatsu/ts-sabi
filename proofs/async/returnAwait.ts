export async function use(x: bigint): Promise<bigint> {
    try {
        return await Promise.resolve(x)
            .then(y => {
                if (y < 0n) { throw -y; }
                return y;
            })
            .finally(() => {});
    } catch {
        return -x;
    } finally {}
}
function use_ensures(x: bigint, result: bigint): boolean {
    return x < 0n ? result === -x : result === x;
}
