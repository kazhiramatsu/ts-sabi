type MaybeText = string | null | undefined;

export function size(text: MaybeText): number {
    return text?.length ?? 0;
}

function size_ensures(text: MaybeText, result: number): boolean {
    return text == null ? Object.is(result, 0) : Object.is(result, text.length);
}

export function head(text: MaybeText): string {
    return text?.charAt?.(0) ?? "";
}

function head_ensures(text: MaybeText, result: string): boolean {
    return result === (text == null ? "" : text.charAt(0));
}

export function suffixSize(text: string | null): number {
    return text?.slice(1).length ?? 0;
}

function suffixSize_ensures(text: string | null, result: number): boolean {
    return Object.is(result, text == null ? 0 : text.slice(1).length);
}

export const first = (text: string | null): string => text?.[0] ?? "";
function first_ensures(text: string | null, result: string): boolean {
    return text === null || text.length === 0 ? result === "" : result === text[0];
}

export function atSize(text: MaybeText, index: number): number {
    return text?.at(index)?.length ?? 0;
}

function atSize_ensures(text: MaybeText, index: number, result: number): boolean {
    return Object.is(result, text == null ? 0 : (text.at(index) ?? "").length);
}
