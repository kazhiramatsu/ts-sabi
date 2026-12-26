export async function constant(): Promise<bigint> {
    return await 42n;
}
function constant_ensures(result: bigint): boolean {
    return result === 42n;
}
