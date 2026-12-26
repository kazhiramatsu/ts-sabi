type Action =
    | { readonly type: "change"; readonly absolute: false; readonly value: bigint }
    | { readonly type: "change"; readonly absolute: true; readonly value: string }
    | { readonly type: "reset" };

type Delta = { readonly value: bigint };
type Name = { readonly value: string };

function adjust(before: bigint, change: Delta): bigint {
    return before + change.value;
}

function adjust_ensures(before: bigint, change: Delta, result: bigint): boolean {
    return result - before === change.value;
}

export function named(x: Action): Name {
    if (x.type === "change" && x.absolute) return x;
    return { value: "" };
}

function named_ensures(x: Action, result: Name): boolean {
    if (x.type === "reset" || !x.absolute) return result.value === "";
    return result.value === x.value;
}

export function update(before: bigint, x: Action): bigint {
    if (x.type === "reset") return 0n;
    if (x.absolute) return BigInt(x.value.length);
    return adjust(before, x);
}

function update_ensures(before: bigint, x: Action, result: bigint): boolean {
    if (x.type === "change" && !x.absolute) return result - before === x.value;
    return result === (x.type === "reset" ? 0n : BigInt(x.value.length));
}
