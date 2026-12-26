export function fillFuture(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[3] = value;
    delete out[2];
    out[1] = 7n;
    out.forEach((x, j) => {
        if (j === 1) {
            out[2] = value;
        }
        if (j === 2) {
            delete out[3];
        }
        if (j === 3) {
            out[4] = value;
        }
    });
    return out;
}

function fillFuture_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === (xs.length < 4 ? 4 : xs.length) &&
        Object.hasOwn(result, i) === (i === 1 || i === 2 || (i !== 3 && Object.hasOwn(xs, i))) &&
        result[i] === (i === 1 ? 7n : i === 2 ? value : i === 3 ? undefined : xs[i]);
}
