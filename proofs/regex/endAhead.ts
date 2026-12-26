export function endAhead(text: string, start: number): number {
    const re = /(?!.)/gsu;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function endAhead_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
