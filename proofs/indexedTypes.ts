interface Balances {
    readonly left: bigint;
    readonly right: bigint;
}
type Side = keyof Balances;
type Amount = Balances[Side];
type Ledger = readonly bigint[];
type Reading =
    | { readonly kind: "count"; readonly value: bigint; readonly delta: bigint }
    | { readonly kind: "text"; readonly value: string; readonly title: string };
type ReadingKey = keyof Reading;
type Variant = Reading["kind"];

export function read(b: Balances, side: Side): Amount {
    return side === "left" ? b.left : b.right;
}
function read_ensures(b: Balances, side: keyof Balances, result: Balances["left" | "right"]): boolean {
    return side === "right" ? result === b.right : result === b.left;
}

export function present(k: ReadingKey): boolean {
    return k === "kind" || k === "value";
}
function present_ensures(k: "kind" | "value", result: boolean): boolean {
    return result;
}

export function variant(r: Reading): Variant {
    return r.kind;
}
function variant_ensures(r: Reading, result: "text" | "count"): boolean {
    return result === r.kind;
}

export function payload(r: Reading): Reading["value"] {
    return r.value;
}
function payload_ensures(r: Reading, result: bigint | string): boolean {
    return result === r.value;
}

export function adjust(x: Ledger[number], delta: Balances["left"]): bigint {
    return x + delta;
}
function adjust_ensures(x: bigint, delta: bigint, result: Ledger[number]): boolean {
    return result - delta === x;
}
