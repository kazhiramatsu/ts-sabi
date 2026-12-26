// This contract deliberately permits either zero sign.
export function copy(x: number): number {
    return x === 0 ? 0 : x;
}

function copy_ensures(x: number, result: number): boolean {
    return Object.is(result, x) || (x === 0 && result === 0);
}
