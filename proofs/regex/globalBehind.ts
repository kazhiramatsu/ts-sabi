export function globalBehind(text: string, start: number): number {
    const re = /(?<=(ab|a)+)c/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function globalBehind_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
