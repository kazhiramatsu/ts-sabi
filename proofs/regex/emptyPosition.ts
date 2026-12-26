export function emptyPosition(text: string): number {
    return /(?<marker>)/.exec(text)?.index ?? -1;
}

function emptyPosition_ensures(input: string, result: number): boolean {
    return (result === 0) === /(?:)/.test(input);
}
