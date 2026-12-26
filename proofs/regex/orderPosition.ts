export function orderPosition(text: string): number {
    return /(?<span>ab)|b/.exec(text)?.index ?? -1;
}

function orderPosition_ensures(input: string, result: number): boolean {
    return result === (input.match(/a(?=b)|b/)?.index ?? -1);
}
