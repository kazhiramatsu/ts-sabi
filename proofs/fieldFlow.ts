type Token =
    | { readonly kind: "count"; readonly value: bigint }
    | { readonly kind: "title"; readonly value: string }
    | { readonly kind: "toggle"; readonly value: boolean };

// Checking a payload's runtime tag can select its type without reading kind.
export function decode(t: Token): bigint {
    if (typeof t.value === "string") return BigInt(t.value.length);
    if ("boolean" !== typeof t.value) return t.value + 2n;
    return t.value ? 1n : 0n;
}

function decode_ensures(t: Token, result: bigint): boolean {
    switch (t.kind) {
        case "count": return result - t.value === 2n;
        case "title": return result === BigInt(t.value.length);
        case "toggle": return result === (t.value ? 1n : 0n);
    }
}

// The comparison depends on data. The positive branch still needs a count.
export function positive(t: Token): bigint {
    if (t.kind === "count" && t.value > 0n) return t.value * 2n;
    return 0n;
}

function positive_ensures(t: Token, result: bigint): boolean {
    if (t.kind !== "count" || t.value <= 0n) return result === 0n;
    return result > 0n && result === t.value + t.value;
}

export function suffix(x: Token, y: Token, enabled: boolean): string {
    if (x.kind !== "title" || !enabled || y.kind !== "title") return "";
    if (BigInt(x.value.length) + BigInt(y.value.length) > 9007199254740991n) return "";
    return x.value + y.value;
}

function suffix_ensures(a: Token, b: Token, flag: boolean, result: string): boolean {
    if (flag && b.kind === "title" && a.kind === "title") {
        const size = BigInt(a.value.length) + BigInt(b.value.length);
        return result === (size > 9007199254740991n ? "" : a.value + b.value);
    }
    return result === "";
}
