export function stopEarly(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[0] = value;
    out[2] = 5n;
    out.forEach((x, j) => {
        if (j === 0) {
            out.length = 1;
        }
        if (j === 2) {
            out[3] = 7n;
        }
    });
    return out;
}

function stopEarly_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 1 &&
        Object.hasOwn(result, i) === (i === 0) &&
        result[i] === (i === 0 ? value : undefined);
}
