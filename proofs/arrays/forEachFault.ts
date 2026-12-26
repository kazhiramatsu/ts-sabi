export function lateWrite(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 1;
    out[0] = value;
    out.forEach((x, j) => {
        if (j === 0) {
            out[1] = value;
        }
        if (j === 1) {
            out[2] = value;
        }
    });
    return out;
}

function lateWrite_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 3 &&
        Object.hasOwn(result, i) === (i === 0 || i === 1 || i === 2) &&
        result[i] === (i === 0 || i === 1 || i === 2 ? value : undefined);
}
