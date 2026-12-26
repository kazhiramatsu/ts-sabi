// Reading a missing code point yields undefined.
function exists(text: string): boolean {
    return text.codePointAt(0) !== undefined;
}

function exists_ensures(text: string, result: boolean): boolean {
    return result;
}

// A code point may span two distinct code units.
function scalar(): number | undefined {
    return "😀".codePointAt(0);
}

function scalar_ensures(result: number | undefined): boolean {
    return result === "😀".charCodeAt(0);
}

// A trail at the requested position cannot pair backwards.
function trail(): number | undefined {
    return "😀".codePointAt(1);
}

function trail_ensures(result: number | undefined): boolean {
    return result === "😀".codePointAt(0);
}

function eager(text: string, positions: readonly number[]): number | undefined {
    return text.codePointAt(positions[0]);
}

function eager_ensures(text: string, positions: readonly number[], result: number | undefined): boolean {
    return true;
}

function partial(text: string, positions: readonly number[]): boolean {
    return text !== "";
}

function partial_ensures(text: string, positions: readonly number[], result: boolean): boolean {
    return result === (text.codePointAt(positions[0]) !== undefined);
}
