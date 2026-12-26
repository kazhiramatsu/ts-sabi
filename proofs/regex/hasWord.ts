export function hasWord(text: string): boolean {
    return /\b/u.test(text);
}

function hasWord_ensures(input: string, result: boolean): boolean {
    return result === /\w/.test(input);
}
