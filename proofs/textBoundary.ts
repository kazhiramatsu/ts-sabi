// A match at the clamped start is at position zero within the suffix.
export function atStart(text: string, key: string, start: number): boolean {
    return text.startsWith(key, start);
}

function atStart_ensures(text: string, key: string, start: number, result: boolean): boolean {
    return result === (text.substring(start).indexOf(key) === 0);
}

// The end position excludes the code unit at that position.
export function atEnd(text: string, key: string, end: number): boolean {
    return text.endsWith(key, end);
}

function atEnd_ensures(text: string, key: string, end: number, result: boolean): boolean {
    return result === text.substring(0, end).endsWith(key);
}

export function bothEnds(text: string, key: string): boolean {
    return text.startsWith(key, undefined) && text.endsWith(key, undefined);
}

function bothEnds_ensures(text: string, key: string, result: boolean): boolean {
    return result === (text.startsWith(key) && text.endsWith(key));
}

export function emptyPattern(text: string, pos: number): boolean {
    return text.startsWith("", pos) && text.endsWith("", pos);
}

function emptyPattern_ensures(text: string, pos: number, result: boolean): boolean {
    return result;
}

// Truncation to 1 puts the boundary in the middle of a surrogate pair.
export function splitPair(): boolean {
    return "😀".endsWith("\uD83D", 1.5) && "😀".startsWith("\uDE00", 1.5);
}

function splitPair_ensures(result: boolean): boolean {
    return result;
}

export function clamped(): boolean {
    return "ab".startsWith("a", -1 / 0) && "ab".endsWith("b", 1 / 0) &&
        "ab".startsWith("a", 0 / 0) && !"ab".endsWith("b", 0 / 0);
}

function clamped_ensures(result: boolean): boolean {
    return result;
}
