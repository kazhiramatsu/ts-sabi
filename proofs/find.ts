const positive = (n: bigint): boolean => n > 0n;
const positive_ensures = (n: bigint, r: boolean): boolean => r === (n >= 1n);

export function firstPositive(xs: readonly bigint[]): bigint | undefined {
    return xs.find(positive);
}

function firstPositive_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === undefined ? xs.every(n => n <= 0n) : result > 0n && xs.includes(result);
}

export function hasPositive(xs: readonly bigint[]): boolean {
    return xs.findIndex(positive) >= 0;
}

function hasPositive_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === xs.some(n => n > 0n);
}

export function absent(xs: readonly string[], key: string): boolean {
    return xs.indexOf(key) === -1;
}

function absent_ensures(xs: readonly string[], key: string, result: boolean): boolean {
    return result === !xs.includes(key);
}

export function present(xs: readonly number[], key: number): boolean {
    return xs.indexOf(key) >= 0;
}

function present_ensures(xs: readonly number[], key: number, result: boolean): boolean {
    return result === (!Number.isNaN(key) && xs.includes(key));
}
