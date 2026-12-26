type Amount = bigint | undefined;
type Order = "direct" | "reverse";

export function width(x: bigint, y: bigint): bigint {
    const order: Order = x <= y ? "direct" : "reverse";
    // The record is local to the implementation.
    const pair: { readonly low: bigint; readonly high: bigint } =
        order === "direct" ? { low: x, high: y } : { low: y, high: x };
    const delta: (bigint) = pair.high - pair.low;
    return delta;
}

function width_ensures(a: bigint, b: bigint, result: bigint): boolean {
    const diff: bigint = a - b;
    return result >= 0n && (result === diff || result === -diff);
}

export function valueOrZero(value: Amount): bigint {
    const saved: Amount = value;
    return saved ?? 0n;
}

function valueOrZero_ensures(value: Amount, result: bigint): boolean {
    return value === undefined ? result === 0n : result === value;
}

export function firstOfTwo(a: number, b: number): number {
    const pair: readonly number[] = [a, b];
    return pair[0];
}

function firstOfTwo_ensures(a: number, b: number, result: number): boolean {
    const matches: boolean = Object.is(a, result);
    return matches;
}
