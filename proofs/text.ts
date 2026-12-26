export const earlier = (a: string, b: string): string => a < b ? a : b;

const earlier_ensures = (a: string, b: string, result: string): boolean =>
    result <= a && result <= b && (result === a || result === b);

export function inOrder(prefix: string, a: string, b: string): boolean {
    const room = 9007199254740991n - BigInt(prefix.length);
    if (BigInt(a.length) > room || BigInt(b.length) > room) return a < b;
    return prefix + a < prefix + b;
}

function inOrder_ensures(prefix: string, a: string, b: string, result: boolean): boolean {
    return result === (a < b);
}

export const bracket = (left: string, text: string, right: string): string =>
    BigInt(left.length) + BigInt(text.length) + BigInt(right.length) > 9007199254740991n
        ? "" : left + text + right;

const bracket_ensures = (left: string, text: string, right: string, result: string): boolean =>
    BigInt(left.length) + BigInt(text.length) + BigInt(right.length) > 9007199254740991n
        ? result === ""
        : result.startsWith(left) && result.endsWith(right) && result.includes(text) &&
          BigInt(result.length) === BigInt(left.length) + BigInt(text.length) + BigInt(right.length);

export function edge(text: string, part: string): boolean {
    return text.startsWith(part) || text.endsWith(part);
}

function edge_ensures(text: string, part: string, result: boolean): boolean {
    return !result || (text.includes(part) && text.length >= part.length);
}

export function unitAt(text: string, i: number): string {
    if (!Number.isInteger(i) || i < 0 || i >= text.length) return "";
    return text[i];
}

function unitAt_ensures(text: string, i: number, result: string): boolean {
    const valid = Number.isInteger(i) && i >= 0 && i < text.length;
    return valid ? result.length === 1 && result === text[i] : result === "";
}

// A supplementary character occupies two code units, each independently accessible.
export function firstUnit(): string {
    return "😀"[0];
}

function firstUnit_ensures(result: string): boolean {
    return result === "\uD83D";
}
