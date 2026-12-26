export function caseUnicode(text: string): boolean {
    return /^[a-z]+$/iu.test(text);
}

function caseUnicode_ensures(input: string, result: boolean): boolean {
    return result === /^[a-zA-ZſK]+$/u.test(input);
}
