export function contains(xs: readonly number[], value: number): boolean {
    return xs.includes(value);
}

function contains_ensures(xs: readonly number[], value: number, result: boolean): boolean {
    if (Number.isNaN(value)) return result === xs.some(x => Number.isNaN(x));
    return result === xs.some(x => x === value);
}

export const hasZero = (xs: readonly number[]): boolean => xs.includes(-0);
const hasZero_ensures = (xs: readonly number[], result: boolean): boolean =>
    result === xs.includes(0);

export function absent(names: readonly string[], name: string): boolean {
    return !names.includes(name);
}

function absent_ensures(names: readonly string[], name: string, result: boolean): boolean {
    return result === names.every(s => s !== name);
}

export function fallback(x: string | null, y: string): string {
    return x ?? y;
}

function fallback_ensures(x: string | null, y: string, result: string): boolean {
    return Object.is(x, null) ? Object.is(result, y) : Object.is(result, x);
}
