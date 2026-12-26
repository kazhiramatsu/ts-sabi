export function broken(x: bigint): bigint {
    try {
        return x;
    } finally {
        x /= x;
    }
}
function broken_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
