export function unequalPosition(text: string): number {
    return /(?:)/.exec(text)?.index ?? -1;
}

function unequalPosition_ensures(input: string, result: number): boolean {
    return result !== (input.match(/[]/)?.index ?? -1);
}
