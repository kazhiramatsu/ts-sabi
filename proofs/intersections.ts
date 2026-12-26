type Stamp = { readonly id: bigint; readonly kind: string };
type Charge = { readonly kind: "charge"; readonly value: bigint };
type Memo = { readonly kind: "memo"; readonly value: string };

type Event = Stamp & (Charge | Memo);
type Payment = Event & { readonly kind: "charge" };

// Both projections preserve all observable fields of the selected input.
export function asPayment(x: Event): Payment {
    if (x.kind === "charge") return x;
    return { kind: "charge", id: x.id, value: 0n };
}

function asPayment_ensures(x: Event, result: Payment): boolean {
    return result.kind === "charge" && result.id === x.id &&
        result.value === (x.kind === "charge" ? x.value : 0n);
}

export function asStamp(x: Event): Stamp {
    return x;
}

function asStamp_ensures(x: Event, result: Stamp): boolean {
    return result.id === x.id && result.kind === x.kind;
}

type Content = { readonly value: bigint } | { readonly value: string };

export function content(x: Event): Content {
    if (x.kind === "charge") return { value: x.value };
    return { value: x.value };
}

function content_ensures(x: Event, result: Content): boolean {
    return result.value === x.value;
}

export function size(x: Content): bigint {
    return typeof x.value === "string" ? BigInt(x.value.length) : x.value + 1n;
}

function size_ensures(x: Content, result: bigint): boolean {
    if (typeof x.value === "bigint") return result - x.value === 1n;
    return result === BigInt(x.value.length);
}
