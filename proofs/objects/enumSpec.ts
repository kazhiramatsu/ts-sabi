enum Flags {
    None,
    Read = 1 << 0,
    Write = 1 << 1,
    Both = Read | Write,
    Same = Both,
    Extra,
    Label = "ready",
}

export function choose(x: bigint): bigint {
    return Flags[Flags.Both] === "Same" && Flags.Label === "ready" &&
        !Object.hasOwn(Flags, Flags.Label) ? x + BigInt(Flags.Extra) : 0n;
}

function choose_ensures(x: bigint, result: bigint): boolean {
    return result === x + 4n;
}
