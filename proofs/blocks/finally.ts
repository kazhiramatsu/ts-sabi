export function use(x: bigint): bigint {
    try { return 2n / x; } catch { return 0n; } finally { x = 0n; }
}
function use_ensures(x: bigint, result: bigint): boolean { return result === (x === 0n ? 0n : 2n / x); }
