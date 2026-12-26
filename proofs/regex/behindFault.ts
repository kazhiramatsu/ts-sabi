export function behindFault(text: string): boolean {
    return /(?<!a)b/.test(text);
}

function behindFault_ensures(input: string, result: boolean): boolean {
    return result === /b/.test(input);
}
