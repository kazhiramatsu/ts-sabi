export function behindPositionFault(text: string): number {
    return text.match(/(?<=a)b/)?.index ?? -1;
}

function behindPositionFault_ensures(input: string, result: number): boolean {
    return result === (/ab/.exec(input)?.index ?? -1);
}
