export function caseKelvinFault(text: string): boolean {
    return /k/iu.test(text);
}

function caseKelvinFault_ensures(input: string, result: boolean): boolean {
    return result === /k/i.test(input);
}
