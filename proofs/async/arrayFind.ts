export async function arrayFind(xs: readonly bigint[], limit: bigint): Promise<bigint> {
    for await (const x of xs) {
        if (x > limit) {
            return x;
        }
    }
    return limit;
}

function arrayFind_ensures(xs: readonly bigint[], cutoff: bigint, result: bigint): boolean {
    return result === (xs.find(value => value >= cutoff + 1n) ?? cutoff);
}
