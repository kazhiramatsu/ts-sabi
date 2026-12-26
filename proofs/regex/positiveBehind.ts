export function positiveBehind(text: string): boolean {
    return /(?<=(ab|a)+)c/.test(text);
}

function positiveBehind_ensures(input: string, result: boolean): boolean {
    return result === /ab?c/.test(input);
}
