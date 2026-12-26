export function first(text: string): string {
    return text.length > 0 ? text[0] : "";
}

function first_ensures(text: string, result: string): boolean {
    return text.length > 0 ? result === text[0] : result === "";
}
