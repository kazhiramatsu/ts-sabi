export function emojiRange(text: string): boolean {
    return /^[\u{1F600}-\u{1F64F}]$/u.test(text);
}

function emojiRange_ensures(input: string, result: boolean): boolean {
    return result === /^\uD83D[\uDE00-\uDE4F]$/.test(input);
}
