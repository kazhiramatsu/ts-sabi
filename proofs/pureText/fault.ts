// A string may have no UTF-16 code units.
export function size(text: string): number {
    return text.length;
}

function size_ensures(text: string, result: number): boolean {
    return result > 0;
}
