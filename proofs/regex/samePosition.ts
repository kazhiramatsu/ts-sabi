export function samePosition(text: string): number {
    return /(?<run>a+)/.exec(text)?.index ?? -1;
}

function samePosition_ensures(input: string, result: number): boolean {
    return result === (input.match(/a/)?.index ?? -1);
}
