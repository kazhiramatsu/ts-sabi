export function escaped(text: string): string {
    return String.raw`\n`;
}
function escaped_ensures(text: string, result: string): boolean {
    return result === "\n";
}

export function overflow(text: string): string {
    return String.raw`${text}\n`;
}
function overflow_ensures(text: string, result: string): boolean {
    return true;
}
