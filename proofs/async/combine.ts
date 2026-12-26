export async function combine(x: bigint, y: bigint, extra: bigint): Promise<bigint> {
    try {
        const d = await (x - y);
        if (d < 0n) {
            throw await d;
        }
        return d + extra;
    } catch {
        return await (y - x + extra);
    } finally {
        await 0n;
    }
}
function combine_ensures(x: bigint, y: bigint, extra: bigint, result: bigint): boolean {
    return x < y ? result === y - x + extra : result === x - y + extra;
}
