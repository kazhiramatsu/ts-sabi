export function caseLongFault(text: string): boolean {
    return /s/i.test(text);
}

function caseLongFault_ensures(input: string, result: boolean): boolean {
    return result === /s/iu.test(input);
}
