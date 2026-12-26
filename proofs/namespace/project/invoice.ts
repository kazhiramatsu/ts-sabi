import { localTax } from "./taxes.js";

export function total(x: bigint): bigint {
    return 2n + localTax.adjust(x);
}

function total_ensures(x: bigint, result: bigint): boolean {
    return result === x + 3n;
}
