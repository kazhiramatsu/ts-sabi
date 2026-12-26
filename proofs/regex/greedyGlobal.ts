export function greedyGlobal(text: string, start: number): number {
    const re = /a{1,3}/g;
    re.lastIndex = start;
    re.test(text);
    return re.lastIndex;
}

function greedyGlobal_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
