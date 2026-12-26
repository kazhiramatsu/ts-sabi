export function stickyPair(text: string, start: number): number {
    const re = /😀|x/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function stickyPair_ensures(input: string, from: number, result: number): boolean {
    return result >= 0 && result <= input.length;
}
