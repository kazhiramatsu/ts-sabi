// A search can start at any binary64 value. substring applies the same
// absolute clamping, so an empty pattern still matches at the end.
export function missing(text: string, key: string, start: number): boolean {
    return text.indexOf(key, start) === -1;
}

function missing_ensures(text: string, key: string, start: number, result: boolean): boolean {
    return result === !text.substring(start).includes(key);
}

export function present(text: string, key: string, start: number): boolean {
    return text.includes(key, start);
}

function present_ensures(text: string, key: string, start: number, result: boolean): boolean {
    return result === (text.indexOf(key, start) >= 0);
}

// The empty pattern matches even at the position just beyond the string.
export function emptyPosition(text: string, start: number): number {
    return text.indexOf("", start);
}

function emptyPosition_ensures(text: string, start: number, result: number): boolean {
    return Object.is(result, text.substring(0, start).length);
}

// Translate a match within a suffix back to the original position.
export function first(text: string, key: string, start: number): number {
    return text.indexOf(key, start);
}

function first_ensures(text: string, key: string, start: number, result: number): boolean {
    const suffix = text.substring(start);
    if (!suffix.includes(key)) return Object.is(result, -1);
    const skipped = BigInt(text.substring(0, start).length);
    return Object.is(result, Number(skipped + BigInt(suffix.indexOf(key))));
}

export function startsHere(text: string, key: string): boolean {
    return text.indexOf(key) === 0;
}

function startsHere_ensures(text: string, key: string, result: boolean): boolean {
    return result === text.startsWith(key);
}

export function defaultStart(text: string, key: string): number {
    return text.indexOf(key, undefined);
}

function defaultStart_ensures(text: string, key: string, result: number): boolean {
    return Object.is(result, text.indexOf(key, -1));
}

// The low surrogate of the first supplementary character matches at
// position 1, even though this position lies inside a surrogate pair.
export function lowSurrogate(): number {
    return "😀😀".indexOf("\uDE00");
}

function lowSurrogate_ensures(result: number): boolean {
    return Object.is(result, 1);
}

// A fractional start is truncated to 1, where the second of three matches begins.
export function overlapping(): number {
    return "aaaa".indexOf("aa", 1.5);
}

function overlapping_ensures(result: number): boolean {
    return Object.is(result, 1);
}
