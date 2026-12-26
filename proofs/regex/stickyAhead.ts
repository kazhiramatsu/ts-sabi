export function stickyAhead(text: string, start: number): number {
    const re = /(?=😀)/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function stickyAhead_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
