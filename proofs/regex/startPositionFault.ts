export function startPositionFault(text: string): number {
    return text.match(/(?<line>a)/m)?.index ?? -1;
}

function startPositionFault_ensures(input: string, result: number): boolean {
    return (result === 0) === /^a/m.test(input);
}
