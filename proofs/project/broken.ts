import { retail } from "./retail.js";
import { base } from "./base.js";

export function fee(x: bigint): bigint {
    return base(x) - retail(x);
}

function fee_ensures(x: bigint, r: bigint): boolean {
    return r === 1n;
}
