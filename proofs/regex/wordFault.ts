export function wordFault(text: string): boolean {
    return /\bcat\b/.test(text);
}

function wordFault_ensures(input: string, result: boolean): boolean {
    return result === /cat/.test(input);
}
