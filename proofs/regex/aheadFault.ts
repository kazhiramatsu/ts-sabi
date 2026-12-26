export function aheadFault(text: string): boolean {
    return /^(?!ab)a/.test(text);
}

function aheadFault_ensures(input: string, result: boolean): boolean {
    return result === /^a/.test(input);
}
