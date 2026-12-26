export async function arrayBreak(xs: readonly bigint[]): Promise<bigint> {
    let found: bigint = -1n;
    for await (const item of xs) {
        if (item * item >= 25n) {
            found = item;
            break;
        }
    }
    return found;
}

function arrayBreak_ensures(xs: readonly bigint[], result: bigint): boolean {
    return result === (xs.find(x => x * x > 24n) ?? -1n);
}
