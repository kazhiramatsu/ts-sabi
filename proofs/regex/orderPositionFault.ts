export function orderPositionFault(text: string): number {
    return /(?<pair>ab)|b/.exec(text)?.index ?? -1;
}

function orderPositionFault_ensures(input: string, result: number): boolean {
    return result === (input.match(/b/)?.index ?? -1);
}
