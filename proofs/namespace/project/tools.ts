export * as money from "./amounts.js";

export class Rates {
    static bump(x: bigint): bigint {
        return x + 1n;
    }

    static bump_ensures(x: bigint, r: bigint): boolean {
        return r === 1n + x;
    }
}
