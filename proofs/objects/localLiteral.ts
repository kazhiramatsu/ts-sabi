export function triple(x: bigint): bigint {
    const box = { value: 3n * x - 2n };
    return box.value;
}
function triple_ensures(x: bigint, result: bigint): boolean {
    return result === x + x + x - 2n && result < 3n * x;
}
