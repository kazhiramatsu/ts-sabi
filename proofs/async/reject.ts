export async function normalize(x: bigint): Promise<bigint> {
    if (x < -18446744073709551616n) {
        throw await x;
    }
    return await x + 1n;
}

function normalize_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
