// Compare with ../unique.ts. Declaration order, syntax, local names
// and contracts may change while every call returns the same value.
export const isText = (value: bigint | string): value is string =>
    typeof value !== "bigint";

export function caption(text: string, show: boolean): string {
    if (!show) return "";
    return text;
}

function caption_ensures(text: string, show: boolean, result: string): boolean {
    return result === (show ? text : "");
}

export const copy = (input: number): number => -(-input);

const copy_ensures = (input: number, result: number): boolean =>
    Object.is(input, result);

export const next = (value: bigint): bigint => 1n + value;

const next_ensures = (value: bigint, result: bigint): boolean =>
    result === value + 1n;

export function magnitude(n: bigint): bigint {
    if (n >= 0n) return n;
    return -n;
}

function magnitude_ensures(n: bigint, result: bigint): boolean {
    return result >= n && result >= -n && (result === n || result === -n);
}
