export function positiveAhead(text: string): boolean {
    return /a(?=bc)b/.test(text);
}

function positiveAhead_ensures(input: string, result: boolean): boolean {
    return result === /abc/.test(input);
}
