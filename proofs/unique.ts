// Determinism of the implementation alone would not show any of these
// postconditions determines an answer. Compare arbitrary candidate results.
export function next(x: bigint): bigint {
    return x + 1n;
}

function next_ensures(x: bigint, result: bigint): boolean {
    return result - x === 1n;
}

export function magnitude(x: bigint): bigint {
    return x < 0n ? -x : x;
}

function magnitude_ensures(x: bigint, result: bigint): boolean {
    return result >= 0n && (result === x || result === -x);
}

export function copy(x: number): number {
    return x;
}

function copy_ensures(x: number, result: number): boolean {
    return Object.is(result, x);
}

export function isText(x: string | bigint): x is string {
    return typeof x === "string";
}

export function caption(x: string, active: boolean): string {
    return active ? x : "";
}

function caption_ensures(x: string, active: boolean, result: string): boolean {
    return active ? result === x : result === "";
}
