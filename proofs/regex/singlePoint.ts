export function singlePoint(text: string): boolean {
    return /^.$/su.test(text);
}

function singlePoint_ensures(input: string, result: boolean): boolean {
    return result === /^(?:[\uD800-\uDBFF][\uDC00-\uDFFF]|[^])$/.test(input);
}
