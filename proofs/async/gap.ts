export async function gap(x: bigint, y: bigint): Promise<bigint> {
    const d = await (x - y);
    if (d < 0n) {
        throw await (-d);
    }
    return await d;
}
function gap_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return x >= y && result === x - y;
}
function gap_rejects(x: bigint, y: bigint, reason: bigint): boolean {
    return x < y && reason === y - x;
}
