export function decimalToken(text: string): boolean {
    return /^\d{2,4}$/.test(text);
}

function decimalToken_ensures(input: string, result: boolean): boolean {
    return result === /^[0-9][0-9][0-9]?[0-9]?$/.test(input);
}
