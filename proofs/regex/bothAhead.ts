export function bothAhead(text: string): boolean {
    return /^(?=.*a)(?=.*b)[ab]+$/.test(text);
}

function bothAhead_ensures(input: string, result: boolean): boolean {
    return result === /^(?:a+b|b+a)[ab]*$/.test(input);
}
