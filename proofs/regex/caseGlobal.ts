export function caseGlobal(text: string, start: number): number {
    const re = /\b\w+\b/giu;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function caseGlobal_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
