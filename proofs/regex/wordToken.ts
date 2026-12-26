export function wordToken(text: string): boolean {
    return /\bcat\b/u.test(text);
}

function wordToken_ensures(input: string, result: boolean): boolean {
    return result === /(?:^|\W)cat(?:$|\W)/u.test(input);
}
