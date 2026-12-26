export function skipHole(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out[0] = value;
    out[1] = 2n;
    out.forEach((x, j) => {
        if (j === 0) {
            delete out[1];
        }
        if (j === 1) {
            out[0] = 0n;
        }
    });
    return out;
}

function skipHole_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 2 &&
        Object.hasOwn(result, i) === (i === 0) &&
        result[i] === (i === 0 ? 0n : undefined);
}
