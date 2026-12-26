export function capturePosition(text: string): number {
    return /(?<tag>ab)c/.exec(text)?.index ?? -1;
}

function capturePosition_ensures(input: string, result: number): boolean {
    return (result >= 0) === /abc/.test(input);
}
