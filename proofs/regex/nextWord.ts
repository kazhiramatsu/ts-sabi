export function nextWord(text: string, start: number): number {
    const re = /\b\w+\b/gu;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}

function nextWord_ensures(input: string, from: number, result: number): boolean {
    return result >= 0 && result <= input.length;
}
