export function binaryWord(text: string): boolean {
    return /^(?:a|b)*$/.test(text);
}

function binaryWord_ensures(input: string, result: boolean): boolean {
    return result === /^[ab]*$/.test(input);
}
