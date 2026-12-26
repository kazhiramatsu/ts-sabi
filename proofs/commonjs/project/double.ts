import Amounts = require("./amounts.js");

function twice(x: bigint): bigint {
    return Amounts.add(x, x);
}

function twice_ensures(x: bigint, out: bigint): boolean {
    return out === 2n * x;
}

export = twice;
