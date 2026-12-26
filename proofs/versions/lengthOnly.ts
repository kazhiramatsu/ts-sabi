// An old caller may rely on copy returning the same number of elements.
export function copy(xs: readonly number[]): readonly number[] {
    return [...xs];
}

function copy_ensures(xs: readonly number[], result: readonly number[]): boolean {
    return xs.length === result.length;
}
