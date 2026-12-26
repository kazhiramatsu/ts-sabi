export function negativeBehind(text: string): boolean {
    return /(?<!a)b/.test(text);
}

function negativeBehind_ensures(input: string, result: boolean): boolean {
    return result === /(?:^|[^a])b/.test(input);
}
