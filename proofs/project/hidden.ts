// Every function still has the same behavior, but callers can no longer
// import fee from the entry module.
import { retail } from "./retail.js";
import { base } from "./base.js";

function fee(x: bigint): bigint {
    return retail(x) - base(x);
}

function fee_ensures(x: bigint, r: bigint): boolean {
    return r === 1n;
}
