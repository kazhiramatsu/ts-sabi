export function caseBoundary(text: string): boolean {
    return /\b/iu.test(text);
}

function caseBoundary_ensures(input: string, result: boolean): boolean {
    return result === /[a-zA-ZſK_0-9]/u.test(input);
}
