export function suffixFault(text: string): boolean {
    return /^ab+$/.test(text);
}

function suffixFault_ensures(input: string, result: boolean): boolean {
    return result === /ab+/.test(input);
}
