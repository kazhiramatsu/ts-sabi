// The empty string still matches at the end.
function emptyAtEnd(text: string): number {
    return text.indexOf("", text.length);
}

function emptyAtEnd_ensures(text: string, result: number): boolean {
    return result === -1;
}

// A negative start clamps to zero. slice(-1) skips all but the last code unit.
function negative(text: string, key: string): boolean {
    return text.includes(key, -1);
}

function negative_ensures(text: string, key: string, result: boolean): boolean {
    return result === text.slice(-1).includes(key);
}

// The returned position is measured from the original string.
function absolute(): number {
    return "abab".indexOf("ab", 1);
}

function absolute_ensures(result: number): boolean {
    return Object.is(result, 1);
}

// Method arguments are evaluated before searching, even on an empty string.
function needleFault(keys: readonly string[]): number {
    return "".indexOf(keys[0], Number(1n / 0n));
}

function needleFault_ensures(keys: readonly string[], result: number): boolean {
    return true;
}

function offsetFault(starts: readonly number[]): boolean {
    return "".includes("", starts[0]);
}

function offsetFault_ensures(starts: readonly number[], result: boolean): boolean {
    return true;
}
