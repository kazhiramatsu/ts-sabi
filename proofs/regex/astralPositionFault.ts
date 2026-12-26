export function astralPositionFault(text: string): number {
    return /(?<=😀)x/u.exec(text)?.index ?? -1;
}

function astralPositionFault_ensures(input: string, result: number): boolean {
    return (result >= 0) === /[]/.test(input);
}
