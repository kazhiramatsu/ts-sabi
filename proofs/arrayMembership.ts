// A search can start at any binary64 value. The contract compares the
// suffix against a separate traversal, including the NaN case.
export function containsNumber(xs: readonly number[], value: number, start: number): boolean {
    return xs.includes(value, start);
}

function containsNumber_ensures(xs: readonly number[], value: number, start: number, result: boolean): boolean {
    const part = xs.slice(start);
    if (Number.isNaN(value)) return result === part.some(x => Number.isNaN(x));
    return result === part.some(x => x === value);
}

export function missing(names: readonly string[], name: string, start: number): boolean {
    return names.indexOf(name, start) === -1;
}

function missing_ensures(names: readonly string[], name: string, start: number, result: boolean): boolean {
    return result === names.slice(start).every(x => x !== name);
}

export function present(amounts: readonly bigint[], key: bigint, start: number): boolean {
    return amounts.includes(key, start);
}

function present_ensures(amounts: readonly bigint[], key: bigint, start: number, result: boolean): boolean {
    return result === (amounts.indexOf(key, start) >= 0);
}

// The answer is the first matching position in the original array.
export function firstFlag(xs: readonly boolean[], key: boolean, start: number): number {
    return xs.indexOf(key, start);
}

function firstFlag_ensures(xs: readonly boolean[], key: boolean, start: number, result: number): boolean {
    const skipped = BigInt(xs.length) - BigInt(xs.slice(start).length);
    return Object.is(result, xs.findIndex((x, i) => BigInt(i) >= skipped && x === key));
}

// Strict equality skips NaN and accepts both signs of zero.
export function firstNumber(xs: readonly number[], key: number, start: number): number {
    return xs.indexOf(key, start);
}

function firstNumber_ensures(xs: readonly number[], key: number, start: number, result: number): boolean {
    const skipped = BigInt(xs.length) - BigInt(xs.slice(start).length);
    return Object.is(result, xs.findIndex((x, i) => BigInt(i) >= skipped && x === key));
}

export function zeroPosition(xs: readonly number[], start: number): number {
    return xs.indexOf(-0, start);
}

function zeroPosition_ensures(xs: readonly number[], start: number, result: number): boolean {
    return Object.is(result, xs.indexOf(0, start));
}

export function defaultStart(xs: readonly string[], key: string): number {
    return xs.indexOf(key, undefined);
}

function defaultStart_ensures(xs: readonly string[], key: string, result: number): boolean {
    return Object.is(result, xs.findIndex(x => x === key));
}
