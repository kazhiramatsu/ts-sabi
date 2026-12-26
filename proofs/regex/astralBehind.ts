export function astralBehind(text: string, start: number): number {
    const re = /(?<=😀)x/uy;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function astralBehind_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
