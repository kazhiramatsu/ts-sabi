export function combine(xs: readonly bigint[], ys: readonly bigint[]): readonly bigint[] {
    if (BigInt(xs.length) + BigInt(ys.length) >= 4294967296n) return [];
    return xs.concat(ys);
}

function combine_ensures(xs: readonly bigint[], ys: readonly bigint[],
        result: readonly bigint[]): boolean {
    const size = BigInt(xs.length) + BigInt(ys.length);
    if (size > 4294967295n) return result.length === 0;
    return BigInt(result.length) === size &&
        xs.every((item, i) => result[i] === item) &&
        ys.every(item => result.includes(item));
}

export function prepend(xs: readonly string[], name: string): readonly string[] {
    if (xs.length === 4294967295) return xs;
    return [name, ...xs];
}

function prepend_ensures(xs: readonly string[], name: string, result: readonly string[]): boolean {
    if (xs.length === 4294967295) return xs.length === result.length;
    return result[0] === name && BigInt(result.length) === BigInt(xs.length) + 1n;
}

type Point = { x: bigint, y: bigint };

export const ends = (x: bigint, y: bigint): readonly Point[] => [{ x, y }, { x: -x, y: -y }];

const ends_ensures = (x: bigint, y: bigint, result: readonly Point[]): boolean =>
    result.length === 2 && result[0].x === x && result[1].y === -y &&
    result[0].x + result[1].x === 0n && result[0].y + result[1].y === 0n;

export const copy = (xs: readonly number[]): readonly number[] => [...xs];

function copy_ensures(xs: readonly number[], result: readonly number[]): boolean {
    return xs.length === result.length && xs.every((x, i) => Object.is(x, result[i]));
}

// Ordinary properties past the final array index do not extend length.
export const append = (xs: readonly bigint[], x: bigint): readonly bigint[] => [...xs, x];
const append_ensures = (xs: readonly bigint[], x: bigint, result: readonly bigint[]): boolean =>
    xs.length === 4294967295 ? result.length === xs.length :
        BigInt(result.length) === BigInt(xs.length) + 1n;
