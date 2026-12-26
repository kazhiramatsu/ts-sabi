export function globalIndexFault(text: string, start: number): number {
    const re = /x*/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function globalIndexFault_ensures(input: string, from: number, result: number): boolean {
    return 0 < result && result <= input.length;
}
