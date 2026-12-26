export function innerPairFault(text: string): boolean {
    return /\B/u.test(text);
}

function innerPairFault_ensures(input: string, result: boolean): boolean {
    return result === /\B/.test(input);
}
