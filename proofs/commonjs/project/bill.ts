import Tax = require("./rates.js");

function bill(x: bigint): bigint {
    return Tax.adjust(x) + 2n;
}

function bill_ensures(x: bigint, out: bigint): boolean {
    return out === x + 3n;
}

export = bill;
