export function emptyFault(text: string): boolean {
    return /^a*$/.test(text);
}

function emptyFault_ensures(input: string, result: boolean): boolean {
    return result === /^a+$/.test(input);
}
