export function globalAhead(text: string, start: number): number {
    const re = /a(?=b(?!c))b/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function globalAhead_ensures(input: string, from: number, result: number): boolean {
    return result >= 0 && result <= input.length;
}
