// The position stays relative to the original array while filtering.
export function matching(xs: readonly bigint[]): readonly bigint[] {
    return xs.filter((x, i) => x === BigInt(i));
}

function matching_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    const kept = xs.filter((value, index) => BigInt(index) === value);
    return result.length === kept.length && kept.every((x, i) => x === result[i]);
}

export function differs(xs: readonly bigint[]): boolean {
    return xs.some((x, i) => x !== BigInt(i));
}

function differs_ensures(xs: readonly bigint[], result: boolean): boolean {
    return result === !xs.every((x, i) => x === BigInt(i));
}

export function firstMatch(xs: readonly bigint[]): bigint | undefined {
    return xs.find((x, i) => x === BigInt(i));
}

function firstMatch_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return result === xs.find((value, index) => BigInt(index) === value);
}

export function matchIndex(xs: readonly bigint[]): number {
    return xs.findIndex((x, i) => x === BigInt(i));
}

function matchIndex_ensures(xs: readonly bigint[], result: number): boolean {
    return Object.is(result, xs.findIndex((value, index) => BigInt(index) === value));
}
