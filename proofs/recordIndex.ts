interface Balances {
    readonly left: bigint;
    readonly right: bigint;
}
type Side = keyof Balances;
type Pair = Record<Side, bigint>;
type Setting = { readonly name: string; readonly active: boolean };

export function read(b: Balances, k: Side): Balances[Side] {
    return b[k];
}
function read_ensures(b: Balances, k: Side, result: bigint): boolean {
    return result === (k === "left" ? b.left : b.right);
}

export function other(b: Pair, k: keyof Pair): bigint {
    return b[k === "left" ? "right" : "left"];
}
function other_ensures(b: Pair, k: Side, result: bigint): boolean {
    return result + b[k] === b["left"] + b.right;
}

export function pick(s: Setting, k: keyof Setting): Setting[keyof Setting] {
    return s[k];
}
function pick_ensures(s: Setting, k: keyof Setting, result: string | boolean): boolean {
    return k === "name" ? result === s.name : result === s["active"];
}

export function quoted(b: Balances): bigint {
    return b["\u006ceft"] - b["right"];
}
function quoted_ensures(b: Balances, result: bigint): boolean {
    return result === b.left - b.right;
}
