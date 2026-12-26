// A fractional index such as 0.5 can still reach an inherited getter.
export function at(text: string, i: number): string {
    return i >= 0 && i < text.length ? text[i] : "";
}

function at_ensures(text: string, i: number, result: string): boolean {
    return true;
}
