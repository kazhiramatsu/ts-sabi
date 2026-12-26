export async function arrayFoldBroken(xs: readonly bigint[]): Promise<bigint> {
    let sum = 0n;
    for await (const item of xs) {
        sum = 2n * sum + item;
    }
    return sum;
}

function arrayFoldBroken_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === xs.reduce((a, x) => a + x, 0n);
}
