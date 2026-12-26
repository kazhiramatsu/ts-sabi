export function stickyBoundFault(text: string, start: number): number {
    const re = /^ab$/my;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function stickyBoundFault_ensures(input: string, from: number, result: number): boolean {
    return result >= 0 && result < input.length;
}
