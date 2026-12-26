export function patch(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[4] = value;
    delete out[1];
    return out;
}

function patch_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === (xs.length < 5 ? 5 : xs.length) &&
        Object.hasOwn(result, i) === (i === 4 || (i !== 1 && Object.hasOwn(xs, i))) &&
        result[i] === (i === 4 ? value : i === 1 ? undefined : xs[i]);
}
