export function size(text: string): number {
    return text.length;
}

function size_ensures(text: string, result: number): boolean {
    return result === text.length;
}
