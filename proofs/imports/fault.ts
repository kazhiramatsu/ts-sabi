export function price(x: import("./types.js", { with: { "resolution-mode": "require" } }).Types.Money): import("./types.js").Types.Money {
    return x * 3n;
}
function price_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
