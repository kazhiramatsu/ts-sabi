export function emptySafe(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.forEach((x, j) => {
        if (j === 0) {
            out[0] = value;
        }
    });
    return out;
}

function emptySafe_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === xs.length &&
        Object.hasOwn(result, i) === Object.hasOwn(xs, i) &&
        result[i] === (i === 0 && Object.hasOwn(xs, i) ? value : xs[i]);
}
