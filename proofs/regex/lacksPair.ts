export function lacksPair(text: string): boolean {
    return !/(?:ab)+?/.test(text);
}

function lacksPair_ensures(input: string, result: boolean): boolean {
    return result !== /ab/.test(input);
}
