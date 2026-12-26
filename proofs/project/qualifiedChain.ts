import * as invoice from "./qualified.js";

export function twice(x: bigint): bigint {
    return invoice.total(invoice.total(x));
}

function twice_ensures(x: bigint, result: bigint): boolean {
    return result === x + 8n;
}
