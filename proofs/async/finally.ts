export function magnitude(x: bigint): Promise<bigint> {
    return Promise.resolve(x).finally(() => {
        if (x < 0n) {
            throw -x;
        }
        return 0n;
    }).catch((e: bigint) => e);
}

function magnitude_ensures(x: bigint, result: bigint): boolean {
    return x < 0n ? result === -x : result === x;
}
