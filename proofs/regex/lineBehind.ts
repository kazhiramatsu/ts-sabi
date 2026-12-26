export function lineBehind(text: string): boolean {
    return /(?<=^a+)b$/m.test(text);
}

function lineBehind_ensures(input: string, result: boolean): boolean {
    return result === /^a+b$/m.test(input);
}
