const enum Flag {
    Read = 1 << 0,
    Write = 1 << 1,
    Both = Read | Write,
    Next,
    Prefix = "read",
    Label = Prefix + "y",
}

export function quote(x: bigint): bigint {
    return Flag.Label === "ready" && Flag.Both === 3
        ? x + BigInt(Flag.Next) - BigInt(Flag.Read)
        : x + BigInt(Flag.Write);
}

function quote_ensures(x: bigint, result: bigint): boolean {
    return result === x + 3n;
}
