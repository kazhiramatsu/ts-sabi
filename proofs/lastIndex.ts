// By default, the first and last searches agree on whether a match exists.
export function missing(text: string, key: string): boolean {
    return text.lastIndexOf(key) === -1;
}

function missing_ensures(text: string, key: string, result: boolean): boolean {
    return result === !text.includes(key);
}

export function defaultPosition(text: string, key: string): number {
    return text.lastIndexOf(key, undefined);
}

function defaultPosition_ensures(text: string, key: string, result: number): boolean {
    return Object.is(result, text.lastIndexOf(key, 0 / 0));
}

// The position limits where a match starts, not where it ends.
export function prefixMatch(text: string, key: string): boolean {
    return text.lastIndexOf(key, -1) >= 0;
}

function prefixMatch_ensures(text: string, key: string, result: boolean): boolean {
    return result === text.startsWith(key);
}

export function emptyPosition(text: string, pos: number): number {
    return text.lastIndexOf("", pos);
}

function emptyPosition_ensures(text: string, pos: number, result: number): boolean {
    if (Number.isNaN(pos)) return Object.is(result, text.length);
    return Object.is(result, text.substring(0, pos).length);
}

// Search for the low surrogate of the second supplementary character.
export function lowSurrogate(): number {
    return "😀😀".lastIndexOf("\uDE00");
}

function lowSurrogate_ensures(result: number): boolean {
    return Object.is(result, 3);
}

export function overlapping(): number {
    return "aaaa".lastIndexOf("aa", 1.5);
}

function overlapping_ensures(result: number): boolean {
    return Object.is(result, 1);
}

// There is a match at or before the given position exactly when the
// first match exists and is at or before the clamped position.
export function foundBy(text: string, key: string, pos: number): boolean {
    return text.lastIndexOf(key, pos) >= 0;
}

function foundBy_ensures(text: string, key: string, pos: number, result: boolean): boolean {
    if (Number.isNaN(pos)) return result === text.includes(key);
    if (!text.includes(key)) return !result;
    return result === (BigInt(text.indexOf(key)) <= BigInt(text.substring(0, pos).length));
}

// Appending the key creates a final occurrence at exactly the old length.
// The guard also covers strings at the ECMAScript length limit.
export function appended(text: string, key: string): number {
    if (BigInt(text.length) + BigInt(key.length) > 9007199254740991n) return -1;
    return (text + key).lastIndexOf(key);
}

function appended_ensures(text: string, key: string, result: number): boolean {
    if (BigInt(text.length) + BigInt(key.length) >= 9007199254740992n) return Object.is(result, -1);
    return Object.is(result, text.length);
}
