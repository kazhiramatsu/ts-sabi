export async function arrayFindBroken(xs: readonly bigint[]): Promise<bigint> {
    for await (const x of xs) {
        if (x > 0n) {
            return x;
        }
    }
    return 0n;
}

function arrayFindBroken_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === (xs.find(x => x >= 0n) ?? 0n);
}
