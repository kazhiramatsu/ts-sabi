export function reset(x: bigint): Promise<bigint> {
    return Promise.resolve(x).finally(() => 0n);
}

function reset_ensures(x: bigint, result: bigint): boolean {
    return result === 0n;
}
