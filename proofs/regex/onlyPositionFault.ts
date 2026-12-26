export function onlyPositionFault(text: string): number {
    return /x/.exec(text)?.index ?? -1;
}

function onlyPositionFault_ensures(input: string, result: number): boolean {
    return result === (input.match(/a/)?.index ?? -1);
}
