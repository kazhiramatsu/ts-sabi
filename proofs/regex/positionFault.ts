export function positionFault(text: string): number {
    return /(?<word>ab)c/.exec(text)?.index ?? -1;
}

function positionFault_ensures(input: string, result: number): boolean {
    return (result >= 0) === /ab/.test(input);
}
