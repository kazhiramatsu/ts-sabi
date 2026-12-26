import { magnitude } from "./amount.js";

export function base(x: bigint): bigint {
    return magnitude(x);
}

function base_ensures(x: bigint, r: bigint): boolean {
    return r === (x < 0n ? -x : x);
}
