export async function normalize(x: bigint): Promise<bigint> {
    try {
        const y = await x;
        if (y < 0n) {
            throw y;
        }
        return await y + 1n;
    } catch {
        return await (1n - x);
    } finally {
        await 0n;
    }
}

function normalize_ensures(x: bigint, result: bigint): boolean {
    return x < 0n ? result === 1n - x : result === x + 1n;
}
