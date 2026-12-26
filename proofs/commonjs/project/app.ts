import Price = require("./amounts.js");
import twice = require("./double.js");

namespace Money {
    function increment(x: bigint): bigint {
        return Price.add(x, 1n);
    }

    function increment_ensures(x: bigint, out: bigint): boolean {
        return out === 1n + x;
    }

    export function charge(x: bigint): bigint {
        return twice(increment(x));
    }

    function charge_ensures(x: bigint, out: bigint): boolean {
        return out === 2n * x + 2n;
    }

    export function main(): bigint {
        return charge(20n);
    }

    function main_ensures(out: bigint): boolean {
        return out === 42n;
    }
}

export = Money;
