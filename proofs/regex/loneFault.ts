export function loneFault(text: string): boolean {
    return /\uD800/u.test(text);
}

function loneFault_ensures(input: string, result: boolean): boolean {
    return result === /\uD800/.test(input);
}
