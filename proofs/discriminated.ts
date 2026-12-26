type Reading =
    | { readonly kind: "count"; readonly value: bigint }
    | { readonly kind: "text"; readonly value: string }
    | { readonly kind: "flag"; readonly value: boolean };

// The final case uses the fact that both earlier cases have returned.
export function weight(r: Reading): bigint {
    switch (r.kind) {
        case "count": return 2n * r.value;
        case "flag": return r.value ? 1n : 0n;
        default: return BigInt(r.value.length);
    }
}

function weight_ensures(r: Reading, result: bigint): boolean {
    if ("text" === r.kind) return result === BigInt(r.value.length);
    if (r.kind !== "count") return (result === 1n) === r.value && (result === 0n || result === 1n);
    return result === r.value + r.value;
}

export function payload(r: Reading): string | boolean | bigint {
    return r.value;
}

function payload_ensures(r: Reading, result: string | boolean | bigint): boolean {
    return result === r.value;
}

export function increment(r: Reading): Reading {
    if (r.kind === "flag" || r.kind === "text") return r;
    return { kind: "count", value: r.value + 1n };
}

function increment_ensures(r: Reading, result: Reading): boolean {
    if (r.kind === "count") return result.kind === "count" && result.value - r.value === 1n;
    return result.kind === r.kind && result.value === r.value;
}

type Result = { readonly ok: true; readonly value: bigint } |
              { readonly ok: false; readonly value: string };

export function outcome(x: Result): bigint {
    return x.ok ? x.value + 1n : -BigInt(x.value.length);
}

function outcome_ensures(x: Result, result: bigint): boolean {
    if (!x.ok) return result + BigInt(x.value.length) === 0n;
    return result - x.value === 1n;
}
