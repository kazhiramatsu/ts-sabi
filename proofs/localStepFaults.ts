export function backwards(x: bigint): bigint {
    let n = x;
    n--;
    return n;
}
function backwards_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}

export function roundtrip(x: number): number {
    let n = x;
    n++;
    n--;
    return n;
}
function roundtrip_ensures(x: number, result: number): boolean {
    return Object.is(result, x);
}
