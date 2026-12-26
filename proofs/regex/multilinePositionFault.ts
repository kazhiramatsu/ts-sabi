export function multilinePositionFault(text: string): number {
    return /^a/m.exec(text)?.index ?? -1;
}

function multilinePositionFault_ensures(input: string, result: number): boolean {
    return result === (/a/m.exec(input)?.index ?? -1);
}
