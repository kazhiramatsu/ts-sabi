export function overlapFault(text: string): boolean {
    return /a(?=b)c/.test(text);
}

function overlapFault_ensures(input: string, result: boolean): boolean {
    return result === /ac/.test(input);
}
