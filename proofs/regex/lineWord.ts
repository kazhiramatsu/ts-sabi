export function lineWord(text: string): boolean {
    return /^\b[0-9]+\b$/mu.test(text);
}

function lineWord_ensures(input: string, result: boolean): boolean {
    return result === /^\d+$/m.test(input);
}
