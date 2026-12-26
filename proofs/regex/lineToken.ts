export function lineToken(text: string): boolean {
    return /^ab$/m.test(text);
}

function lineToken_ensures(input: string, result: boolean): boolean {
    return result === /(?:^|[\n\r\u2028\u2029])ab(?:$|[\n\r\u2028\u2029])/.test(input);
}
