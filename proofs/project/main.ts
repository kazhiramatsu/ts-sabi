// Both imports use the same instance of the amount module.
import { retail } from "./retail.js";
import { base } from "./base.js";

export function fee(x: bigint): bigint {
    return retail(x) - base(x);
}

function fee_ensures(x: bigint, r: bigint): boolean {
    return r === 1n;
}
