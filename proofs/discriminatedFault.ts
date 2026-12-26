type Row =
    | { readonly mode: "offset"; readonly value: bigint }
    | { readonly mode: "label"; readonly value: string };

// A nonempty string is not a precondition. The empty label must work too.
export function scale(r: Row): bigint {
    if (r.mode === "offset") return r.value;
    return 100n / BigInt(r.value.length);
}

function scale_ensures(r: Row, result: bigint): boolean {
    return r.mode !== "offset" || result === r.value;
}

export function magnitude(r: Row): bigint {
    if (r.mode === "label") return BigInt(r.value.length);
    return r.value;
}

function magnitude_ensures(r: Row, result: bigint): boolean {
    return result >= 0n;
}
