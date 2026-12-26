export function negativePosition(text: string): number {
    return /(?<digits>[0-9]+)/.exec(text)?.index ?? -1;
}

function negativePosition_ensures(input: string, result: number): boolean {
    return (result === -1) === !/\d/.test(input);
}
