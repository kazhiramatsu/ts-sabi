import * as prices from "./prices.js";

export function total(x: bigint): bigint {
    return prices.addTax(prices.discount(prices.addTax(x)));
}

function total_ensures(x: bigint, result: bigint): boolean {
    return result === x + 4n;
}
