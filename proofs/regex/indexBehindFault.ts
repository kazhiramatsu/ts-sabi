export function indexBehindFault(text: string, start: number): number {
    const re = /(?<!a)b/gy;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}

function indexBehindFault_ensures(input: string, from: number, result: number): boolean {
    return 0 < result && result <= input.length;
}
