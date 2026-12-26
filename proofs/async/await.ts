export async function use(x: bigint): Promise<bigint> {
    const y = await x;
    return y + 1n;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
