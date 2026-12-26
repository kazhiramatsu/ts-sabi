export function negativeAhead(text: string): boolean {
    return /^(?!.*x)[a-z]*$/.test(text);
}

function negativeAhead_ensures(input: string, result: boolean): boolean {
    return result === /^[a-wy-z]*$/.test(input);
}
