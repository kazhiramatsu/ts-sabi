export function pointFault(text: string): boolean {
    return /^.$/su.test(text);
}

function pointFault_ensures(input: string, result: boolean): boolean {
    return result === /^.$/s.test(input);
}
