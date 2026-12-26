type Input = string | bigint | null | undefined;

export function score(x: Input): bigint {
    if (x === null || undefined === x) return 0n;
    if (typeof x === "string") return BigInt(x.length);
    return x < 0n ? -x : x;
}

function score_ensures(x: Input, result: bigint): boolean {
    if (typeof x === "bigint") return result >= 0n && (result === x || result === -x);
    if (typeof x === "string") return result === BigInt(x.length);
    return result === 0n;
}

const isAmount = (x: bigint | string): x is bigint => typeof x === "bigint";

export const doubled = (x: bigint | string): bigint | string =>
    isAmount(x) ? x * 2n : BigInt(x.length) * 2n <= 9007199254740991n ? x + x : x;

const doubled_ensures = (x: bigint | string, result: bigint | string): boolean =>
    typeof x === "string" ? result === (BigInt(x.length) * 2n <= 9007199254740991n ? x + x : x)
        : typeof result === "bigint" && result - x === x;

export function isNonempty(x: string | null): boolean {
    return x !== null && x.length > 0;
}

function isNonempty_ensures(x: string | null, result: boolean): boolean {
    return result === !(x === null || x.length === 0);
}

export function keepFinite(x: number | null | undefined): number {
    if (typeof x !== "number" || !Number.isFinite(x)) return 0;
    return x;
}

function keepFinite_ensures(x: number | null | undefined, result: number): boolean {
    return typeof x === "number" && Number.isFinite(x) ?
        Object.is(x, result) : Object.is(result, 0);
}
