import { sum } from "./triangular.js";

export function twice(n: bigint): bigint {
    return sum(n) + sum(n);
}

function twice_ensures(n: bigint, r: bigint): boolean {
    return n <= 0n ? r === 0n : r === n * (n + 1n);
}
