export function lineFault(text: string): boolean {
    return /^a$/m.test(text);
}

function lineFault_ensures(input: string, result: boolean): boolean {
    return result === /^a$/.test(input);
}
