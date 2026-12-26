export function nestedAhead(text: string): boolean {
    return /a(?=b(?!c))b/.test(text);
}

function nestedAhead_ensures(input: string, result: boolean): boolean {
    return result === /ab(?:[^c]|$)/.test(input);
}
