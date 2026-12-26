export function sum(n: bigint): bigint {
    if (n <= 0n) return 0n;
    return n + sum(n - 1n);
}

function sum_ensures(n: bigint, r: bigint): boolean {
    return n <= 0n ? r === 0n : 2n * r === n * (n + 1n);
}
