export function missing(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 0;
    out[3] = undefined;
    return out;
}

function missing_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 4 &&
        Object.hasOwn(result, i) === false &&
        result[i] === undefined;
}
