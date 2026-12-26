export function wrong(x: bigint): bigint {
    try {
        return 2n * x;
    } finally {
        return x + 1n;
    }
}
function wrong_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
