export function insideWord(text: string): boolean {
    return /\Bcat\B/.test(text);
}

function insideWord_ensures(input: string, result: boolean): boolean {
    return result === /\wcat\w/.test(input);
}
