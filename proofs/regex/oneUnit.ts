export function oneUnit(text: string): boolean {
    return /^.$/s.test(text);
}

function oneUnit_ensures(input: string, result: boolean): boolean {
    return result === /^[\s\S]$/.test(input);
}
