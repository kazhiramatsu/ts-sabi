export function partial(x: bigint): bigint {
    try {
        return 1n / x;
    } catch {
        return 0n;
    }
}
function partial_ensures(x: bigint, result: bigint): boolean {
    return result === 1n / x;
}
