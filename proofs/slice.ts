export const restore = (s: string, i: number): string => s.slice(0, i) + s.slice(i);
const restore_ensures = (s: string, i: number, result: string): boolean => result === s;

export function rotate(s: string, i: number): string {
    return s.slice(i) + s.slice(0, i);
}

function rotate_ensures(s: string, i: number, result: string): boolean {
    return result.length === s.length;
}

export function between(s: string, a: number, b: number): string {
    return s.substring(a, b);
}

function between_ensures(s: string, a: number, b: number, result: string): boolean {
    return result === s.substring(b, a) && result.length <= s.length;
}

export const dropLast = (xs: readonly bigint[]): readonly bigint[] => xs.slice(0, -1);

const dropLast_ensures = (xs: readonly bigint[], result: readonly bigint[]): boolean =>
    xs.length === 0 ? result.length === 0 :
        BigInt(result.length) + 1n === BigInt(xs.length);
