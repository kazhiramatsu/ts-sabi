// Both methods use the same position conversion, including NaN and fractions.
export function missing(text: string, position: number): boolean {
    return Number.isNaN(text.charCodeAt(position));
}

function missing_ensures(text: string, position: number, result: boolean): boolean {
    return result === (text.charAt(position) === "");
}

export function code(text: string, position: number): number {
    return text.charAt(position).charCodeAt(0);
}

function code_ensures(text: string, position: number, result: number): boolean {
    return Object.is(result, text.charCodeAt(position));
}

export function first(text: string): string {
    return text.charAt(0);
}

function first_ensures(text: string, result: string): boolean {
    return result === text.substring(0, 1);
}

// An index guarded by an integer test agrees with a checked indexed read.
export function checked(text: string, i: number): string {
    if (!Number.isInteger(i) || i < 0 || i >= text.length) return "";
    return text[i];
}

function checked_ensures(text: string, i: number, result: string): boolean {
    if (!Number.isInteger(i) || i < 0 || i >= text.length) return result === "";
    return result === text.charAt(i);
}

// Even a nonempty string cannot be indexed backwards by charAt.
export function before(text: string): string {
    return text.charAt(-1);
}

function before_ensures(text: string, result: string): boolean {
    return result === "";
}

export function upper(): string {
    return "😀".charAt(0);
}

function upper_ensures(result: string): boolean {
    return result === "\uD83D";
}

export function lower(): number {
    return "😀".charCodeAt(1);
}

function lower_ensures(result: number): boolean {
    return Object.is(result, 56832);
}

// ToIntegerOrInfinity truncates towards zero. These reads visit the
// two halves of a single supplementary character.
export function fractional(): string {
    return "😀".charAt(-0.75) + "😀".charAt(1.5);
}

function fractional_ensures(result: string): boolean {
    return result === "😀";
}

export function special(): boolean {
    return "A".charAt(0 / 0) === "A" && "A".charCodeAt(-0) === 65 &&
        "A".charAt(-1 / 0) === "" && Number.isNaN("A".charCodeAt(1 / 0));
}

function special_ensures(result: boolean): boolean {
    return result;
}
