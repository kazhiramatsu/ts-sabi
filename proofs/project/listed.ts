import { discount, addTax } from "./prices.js";

function receipt(x: bigint): bigint {
    return addTax(discount(x));
}
function receipt_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}

export { receipt };
