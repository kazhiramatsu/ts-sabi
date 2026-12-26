export function casePosition(text: string): number {
    return /(?<letter>K+)/iu.exec(text)?.index ?? -1;
}

function casePosition_ensures(input: string, result: number): boolean {
    return result === (input.match(/K/iu)?.index ?? -1);
}
