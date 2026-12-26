export function deleteLength(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[1] = value;
    delete out[1];
    return out;
}

function deleteLength_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === xs.length &&
        Object.hasOwn(result, i) === (i !== 1 && Object.hasOwn(xs, i)) &&
        result[i] === (i === 1 ? undefined : xs[i]);
}
