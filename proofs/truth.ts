// A falsy, present value distinguishes logical OR from nullish coalescing.
export const label = (s: string | null | undefined): string => s || "empty";

function label_ensures(s: string | null | undefined, result: string): boolean {
    if (s === null || s === undefined || s === "") return result === "empty";
    return result === s;
}

function nonempty(s: string | null): boolean {
    if (!s) return false;
    return s.length > 0;
}

function nonempty_ensures(s: string | null, result: boolean): boolean {
    return result === (s !== null && s !== "");
}

export function quotient(x: bigint): bigint {
    return x && 100n / x;
}

function quotient_ensures(x: bigint, result: bigint): boolean {
    return x === 0n ? result === 0n : result === 100n / x;
}

export function classify(x: number): boolean {
    return Boolean(x);
}

function classify_ensures(x: number, result: boolean): boolean {
    return result === (x !== 0 && x === x);
}

export const choose = (x: number, y: number): number => x || y;

const choose_ensures = (x: number, y: number, result: number): boolean =>
    Number.isNaN(x) || x === 0 ? Object.is(result, y) : Object.is(result, x);

export function prefix(s: string | undefined): string | undefined {
    return s && (BigInt(s.length) < 9007199254740991n ? s + "!" : s);
}

function prefix_ensures(s: string | undefined, result: string | undefined): boolean {
    return s === undefined || s === "" || BigInt(s.length) === 9007199254740991n
        ? result === s : result === s + "!";
}
