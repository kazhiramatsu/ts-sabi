// The start is absolute. A negative position clamps to zero.
function negative(): boolean {
    return "ab".startsWith("b", -1);
}

function negative_ensures(result: boolean): boolean {
    return result;
}

// An explicit undefined end position means the full string length.
function defaultEnd(): boolean {
    return "ab".endsWith("b", undefined);
}

function defaultEnd_ensures(result: boolean): boolean {
    return !result;
}

// A pattern that would extend to the left of the string cannot match.
function tooLong(): boolean {
    return "ab".endsWith("ab", 1);
}

function tooLong_ensures(result: boolean): boolean {
    return result;
}

// A missing receiver fails before the position expression is evaluated.
function receiverFault(xs: readonly string[]): boolean {
    return xs[0].startsWith("", Number(1n / 0n));
}

function receiverFault_ensures(xs: readonly string[], result: boolean): boolean {
    return true;
}

// The position expression is evaluated even when the pattern is empty.
function endFault(): boolean {
    return "".endsWith("", Number(1n / 0n));
}

function endFault_ensures(result: boolean): boolean {
    return true;
}
