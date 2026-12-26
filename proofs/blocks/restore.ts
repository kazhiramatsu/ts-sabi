export function restore(x: bigint, y: bigint): bigint {
    let a = x;
    try {
        a += y;
        return a;
    } finally {
        a *= 3n;
        x = a;
    }
}
function restore_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result === x + y;
}
