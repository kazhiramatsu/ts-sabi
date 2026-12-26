export function surrogatePositionFault(text: string): number {
    return /(?<=\uD800)x/u.exec(text)?.index ?? -1;
}

function surrogatePositionFault_ensures(input: string, result: number): boolean {
    return (result >= 0) === /[]/.test(input);
}
