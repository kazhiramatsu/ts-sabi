export function surrogateFault(text: string): boolean {
    return /^😀$/.test(text);
}

function surrogateFault_ensures(input: string, result: boolean): boolean {
    return result === /^[😀]$/.test(input);
}
