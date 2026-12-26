export function stickyBehind(text: string, start: number): number {
    const re = /(?<=a)b/y;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function stickyBehind_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
