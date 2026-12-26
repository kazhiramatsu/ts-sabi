const enum Price {
    Base = 5,
    Total,
}

export function fee(x: bigint): bigint {
    return x + BigInt(Price.Total);
}

function fee_ensures(x: bigint, result: bigint): boolean {
    return result === x + 5n;
}
