export function repeatGlobal(text: string, start: number): number {
    const re = /a+?/g;
    re.lastIndex = start;
    re.test(text);
    re.test(text);
    return re.lastIndex;
}

function repeatGlobal_ensures(input: string, from: number, result: number): boolean {
    return 0 <= result && result <= input.length;
}
