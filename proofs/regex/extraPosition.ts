export function extraPosition(text: string): number {
    return text.match(/a|(?<=a)b/)?.index ?? -1;
}

function extraPosition_ensures(input: string, result: number): boolean {
    return result === (/a/.exec(input)?.index ?? -1);
}
