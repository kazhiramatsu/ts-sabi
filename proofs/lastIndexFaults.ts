// The first and last occurrence can differ even when matches overlap.
function overlap(): number {
    return "aaa".lastIndexOf("aa");
}

function overlap_ensures(result: number): boolean {
    return Object.is(result, 0);
}

// NaN allows matches throughout the entire receiver.
function nanPosition(): number {
    return "ab".lastIndexOf("b", 0 / 0);
}

function nanPosition_ensures(result: number): boolean {
    return Object.is(result, -1);
}

// A negative position clamps to zero, even when the key is nonempty.
function negative(): number {
    return "ab".lastIndexOf("ab", -1);
}

function negative_ensures(result: number): boolean {
    return Object.is(result, -1);
}

function empty(text: string): number {
    return text.lastIndexOf("", undefined);
}

function empty_ensures(text: string, result: number): boolean {
    return result === -1;
}

// The position is evaluated before testing whether the pattern can fit.
function eager(): number {
    return "".lastIndexOf("x", Number(1n / 0n));
}

function eager_ensures(result: number): boolean {
    return true;
}
