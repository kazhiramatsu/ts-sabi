export function crossBehind(text: string): boolean {
    return /a(?=b(?<=ab)c)b/.test(text);
}

function crossBehind_ensures(input: string, result: boolean): boolean {
    return result === /abc/.test(input);
}
