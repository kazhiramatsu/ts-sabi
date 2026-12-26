type Cash = import("./types.js", { with: { "resolution-mode": "import" } }).Types.Money;
type Rate = import("./types.js").Types.Nested.Rate;

function addFee(x: Cash): Cash {
    return x + 1n;
}
function addFee_ensures(x: Cash, result: Cash): boolean {
    return result === 1n + x;
}

export function invoice(x: Cash, count: import("./types.js").Count, rate: Rate): Cash {
    return addFee(x) * count * rate;
}
function invoice_ensures(x: Cash, count: bigint, rate: Rate, result: Cash): import("./types.js").Types.Truth {
    return result === x * count * rate + rate * count;
}
