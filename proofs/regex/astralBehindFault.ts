export function astralBehindFault(text: string): boolean {
    return /(?<=^.)x/u.test(text);
}

function astralBehindFault_ensures(input: string, result: boolean): boolean {
    return result === /(?<=^.)x/.test(input);
}
