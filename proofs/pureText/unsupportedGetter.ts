// A readonly property can be implemented by a getter which changes state.
export function size(input: { readonly length: number }): number {
    return input.length;
}

function size_ensures(input: { readonly length: number }, result: number): boolean {
    return result === input.length;
}
