export function dotFault(text: string): boolean {
    return /^.$/.test(text);
}

function dotFault_ensures(input: string, result: boolean): boolean {
    return result === /^[^]$/.test(input);
}
