export function casePositionFault(text: string): number {
    return text.match(/(?<letter>s)/iu)?.index ?? -1;
}

function casePositionFault_ensures(input: string, result: number): boolean {
    return (result >= 0) === /[sS]/u.test(input);
}
