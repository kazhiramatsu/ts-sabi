export function astralPosition(text: string): number {
    return text.match(/(?<=😀)(?<next>x)/u)?.index ?? -1;
}

function astralPosition_ensures(input: string, result: number): boolean {
    return (result !== -1) === /😀x/u.test(input);
}
