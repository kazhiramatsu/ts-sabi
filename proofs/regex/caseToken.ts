export function caseToken(text: string): boolean {
    return /^ab+$/i.test(text);
}

function caseToken_ensures(input: string, result: boolean): boolean {
    return result === /^[Aa][bB]+$/.test(input);
}
