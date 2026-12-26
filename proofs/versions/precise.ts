// Same implementation results as ../ambiguous.ts. Narrow the accepted
// candidates to the magnitude, positive zero and one specified label.
export function nonnegative(x: bigint): bigint {
    return x < 0n ? -x : x;
}

function nonnegative_ensures(x: bigint, result: bigint): boolean {
    return result >= 0n && (result === x || result === -x);
}

export function zero(): number {
    return 0;
}

function zero_ensures(result: number): boolean {
    return Object.is(result, 0);
}

type Entry = { readonly id: bigint; readonly label: string };

export function entry(id: bigint): Entry {
    return { id, label: "" };
}

function entry_ensures(id: bigint, result: Entry): boolean {
    return result.id === id && result.label === "";
}

export function invert(x: boolean): boolean {
    return !x;
}

function invert_ensures(x: boolean, result: boolean): boolean {
    return result === !x;
}
