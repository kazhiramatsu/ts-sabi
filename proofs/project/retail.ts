import { magnitude } from "./amount.js";

export const retail = (x: bigint): bigint => magnitude(x) + 1n;

function retail_ensures(x: bigint, r: bigint): boolean {
    return r === 1n + (x < 0n ? -x : x);
}
