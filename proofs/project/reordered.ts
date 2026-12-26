// Reorder the two dependencies and express subtraction as addition.
import { base } from "./base.js";
import { retail } from "./retail.js";

export const fee = (x: bigint): bigint => retail(x) + (-base(x));

function fee_ensures(x: bigint, r: bigint): boolean {
    return r === 1n;
}
