export function last(xs: readonly bigint[]): bigint | undefined {
    return xs.at(-1);
}

function last_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return xs.length === 0 ? result === undefined : result === xs[xs.length - 1];
}

export const initial = (s: string): string => s.at(0) ?? "";
const initial_ensures = (s: string, result: string): boolean =>
    s.length === 0 ? result === "" : result === s[0];

export function get(xs: readonly boolean[], i: number): boolean | undefined {
    return xs.at(i);
}

function get_ensures(xs: readonly boolean[], i: number, result: boolean | undefined): boolean {
    if (Number.isInteger(i) && i >= 0 && i < xs.length) return result === xs[i];
    if (!Number.isFinite(i) && !Number.isNaN(i)) return result === undefined;
    return true;
}
