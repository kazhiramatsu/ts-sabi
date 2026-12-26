export async function shift(x: bigint, y: bigint): Promise<bigint> {
    try {
        return await (x + y);
    } finally {
        await 0n;
    }
}
function shift_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result === x - y;
}
