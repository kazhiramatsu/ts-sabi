export function startPosition(text: string): number {
    return text.match(/(?<token>a)b/m)?.index ?? -1;
}

function startPosition_ensures(input: string, result: number): boolean {
    return (result === 0) === /^ab/.test(input);
}
