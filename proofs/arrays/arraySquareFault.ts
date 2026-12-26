export function hiddenSquare(xs: readonly bigint[]): boolean {
    return xs.some(x => x * x === 15241578750190521n);
}

function hiddenSquare_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.some(y => y * y < 0n);
}
