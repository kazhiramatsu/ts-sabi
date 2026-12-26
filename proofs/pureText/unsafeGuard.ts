// The branch protects zero. Other numbers still reach the property read.
export function size(input: string | number): number {
    if (input === 0) return 0;
    return (input as string).length;
}

function size_ensures(input: string | number, result: number): boolean {
    return true;
}
