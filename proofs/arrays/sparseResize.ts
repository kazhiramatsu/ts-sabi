export function shrinkGrow(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out.length = 6;
    out[4] = undefined;
    return out;
}

function shrinkGrow_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 6 &&
        Object.hasOwn(result, i) === (i === 4 || (Object.hasOwn(xs, i) && i < 2)) &&
        result[i] === (Object.hasOwn(xs, i) && i < 2 ? xs[i] : undefined);
}
