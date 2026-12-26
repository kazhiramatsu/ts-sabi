export function use(x: bigint): Promise<bigint> {
    return Promise.resolve(x).then(y => y - 1n);
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
