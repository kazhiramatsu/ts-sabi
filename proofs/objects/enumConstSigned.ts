const enum Offset {
    Debt = -7,
    Next,
    Double = Next * 2,
}

export function adjust(x: bigint): bigint {
    return 2n * x + BigInt(Offset.Next) + BigInt(Offset["Next"]) - BigInt(Offset.Double);
}

function adjust_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x;
}
