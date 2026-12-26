export function use(x: bigint): Promise<bigint> {
    return Promise.resolve(x)
        .then(y => {
            if (y < 0n) { throw -y; }
            return y;
        })
        .catch((err: bigint) => err)
        .then(z => z + 1n);
}
function use_ensures(x: bigint, result: bigint): boolean {
    return x < 0n ? result === 1n - x : result === x + 1n;
}
