enum Offset {
    Debt = -7,
    Next,
    Mask = ~Offset.Debt,
    High = -1 >>> 0,
}

export function adjust(x: bigint): bigint {
    return Offset[-6] === "Next" && Offset[Offset.High] === "High" &&
        Offset.Mask === 6 ? x + BigInt(Offset.Next) : 0n;
}

function adjust_ensures(x: bigint, result: bigint): boolean {
    return result === x - 6n && result < x;
}
